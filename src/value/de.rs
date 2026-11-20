use std::fmt;
use std::result;
use std::cell::Cell;
use std::marker::PhantomData;
use std::borrow::Cow;

use serde::Deserialize;
use serde::de::{self, Deserializer, IntoDeserializer, Visitor};
use serde::de::{SeqAccess, MapAccess, VariantAccess};

use crate::Figment;
use crate::error::{Error, Kind, Result};
use crate::key::KeyPath;
use crate::util::dict;
use crate::value::{Value, Num, Empty, Dict, Tag};

pub(crate) struct MissingFieldDeserializer<'a, P: KeyPath + ?Sized>(pub &'a P);

impl<'de, P: KeyPath + ?Sized> Deserializer<'de> for MissingFieldDeserializer<'_, P> {
    type Error = Error;

    fn deserialize_any<V: Visitor<'de>>(self, _: V) -> Result<V::Value> {
        Err(Error::missing_field(self.0))
    }

    fn deserialize_option<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value> {
        visitor.visit_none::<Error>()
            .map_err(|_| Error::missing_field(self.0))
    }

    serde::forward_to_deserialize_any! {
        bool u8 u16 u32 u64 i8 i16 i32 i64 f32 f64 char str string seq enum
        bytes byte_buf map struct unit newtype_struct ignored_any unit_struct
        tuple_struct tuple identifier
    }
}

pub trait Interpreter {
    fn interpret_as_bool(v: &Value) -> Cow<'_, Value> {
        Cow::Borrowed(v)
    }

    fn interpret_as_num(v: &Value) -> Cow<'_, Value> {
        Cow::Borrowed(v)
    }
}

pub struct DefaultInterpreter;
impl Interpreter for DefaultInterpreter { }

pub struct LossyInterpreter;
impl Interpreter for LossyInterpreter {
    fn interpret_as_bool(v: &Value) -> Cow<'_, Value> {
        v.to_bool_lossy()
            .map(|b| Cow::Owned(Value::Bool(v.tag(), b)))
            .unwrap_or(Cow::Borrowed(v))
    }

    fn interpret_as_num(v: &Value) -> Cow<'_, Value> {
        v.to_num_lossy()
            .map(|n| Cow::Owned(Value::Num(v.tag(), n)))
            .unwrap_or(Cow::Borrowed(v))
    }
}

pub struct ConfiguredValueDe<'c, I = DefaultInterpreter> {
    pub config: &'c Figment,
    pub value: &'c Value,
    pub readable: Cell<bool>,
    _phantom: PhantomData<I>
}

impl<'c, I: Interpreter> ConfiguredValueDe<'c, I> {
    pub fn from(config: &'c Figment, value: &'c Value) -> Self {
        Self { config, value, readable: Cell::from(true), _phantom: PhantomData }
    }
}

/// Like [`serde::forward_to_deserialize_any`] but applies `$apply` to
/// `&self` first, then calls `deserialize_any()` on the returned value:
///   - $apply(&self).deserialize_any(visitor)
macro_rules! apply_then_forward_to_deserialize_any {
    ( $( $($f:ident),+ => |$this:pat| $apply:expr),* $(,)? ) => {
        $(
            $(
                fn $f<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value> {
                    let $this = &self;
                    $apply.deserialize_any(visitor)
                }
            )+
        )*
    }
}

// Extraction and map/sequence access attach error context at input boundaries.
impl<'de: 'c, 'c, I: Interpreter> Deserializer<'de> for ConfiguredValueDe<'c, I> {
    type Error = Error;

    fn deserialize_any<V>(self, v: V) -> Result<V::Value>
        where V: de::Visitor<'de>
    {
        match *self.value {
            Value::String(_, ref s) => v.visit_str(s),
            Value::Char(_, c) => v.visit_char(c),
            Value::Bool(_, b) => v.visit_bool(b),
            Value::Num(_, n) => n.deserialize_any(v),
            Value::Empty(_, e) => e.deserialize_any(v),
            Value::Dict(_, ref map) => v.visit_map(MapDe::<Self>::new(map, self.config)),
            Value::Array(_, ref seq) => v.visit_seq(SeqDe::<Self>::new(seq, self.config)),
        }
    }

    fn deserialize_option<V>(self, visitor: V) -> Result<V::Value>
        where V: Visitor<'de>
    {
        match self.value {
            Value::Empty(_, val) => val.deserialize_any(visitor),
            _ => visitor.visit_some(self)
        }
    }

    fn deserialize_struct<V: Visitor<'de>>(
        self,
        name: &'static str,
        _fields: &'static [&'static str],
        visitor: V
    ) -> Result<V::Value> {
        use crate::value::magic::*;

        match name {
            Value::NAME => Value::deserialize_from(self, visitor),
            RelativePathBuf::NAME => RelativePathBuf::deserialize_from(self, visitor),
            Tagged::<()>::NAME => Tagged::<()>::deserialize_from(self, visitor),
            // SelectedProfile::NAME => SelectedProfile::deserialize_from(self, visitor),
            _ => self.deserialize_any(visitor)
        }
    }

    fn deserialize_enum<V: Visitor<'de>>(
        self,
        _: &'static str,
        _: &'static [&'static str],
        v: V,
    ) -> Result<V::Value> {
        use serde::de::value::MapAccessDeserializer;

        match self.value {
            Value::String(_, s) => v.visit_enum((&**s).into_deserializer()),
            Value::Dict(_, ref map) => {
                let map_access = MapDe::<Self>::new(map, self.config);
                v.visit_enum(MapAccessDeserializer::new(map_access))
            }
            Value::Num(_, n) if n.to_u32().is_some() => {
                let tag = n.to_u32().unwrap();
                v.visit_enum(tag.into_deserializer())
            }
            _ => self.deserialize_any(v)
        }
    }

    fn deserialize_newtype_struct<V: Visitor<'de>>(
        self,
        _name: &'static str,
        visitor: V,
    ) -> Result<V::Value> {
        visitor.visit_newtype_struct(self)
    }

    fn is_human_readable(&self) -> bool {
        let val = self.readable.get();
        self.readable.set(!val);
        val
    }

    apply_then_forward_to_deserialize_any! {
        deserialize_bool =>
            |de| I::interpret_as_bool(de.value),
        deserialize_u8, deserialize_u16, deserialize_u32, deserialize_u64,
        deserialize_i8, deserialize_i16, deserialize_i32, deserialize_i64,
        deserialize_f32, deserialize_f64 =>
            |de| I::interpret_as_num(de.value),
    }

    serde::forward_to_deserialize_any! {
        char str
        string seq bytes byte_buf map unit
        ignored_any unit_struct tuple_struct tuple identifier
    }
}

use super::dict::Iter;

pub trait MakeDeserializer<'v> {
    type Args: Copy;

    fn make_deserializer(value: &'v Value, args: Self::Args) -> Self;
}

impl<'v, I: Interpreter> MakeDeserializer<'v> for ConfiguredValueDe<'v, I> {
    type Args = &'v Figment;

    fn make_deserializer(value: &'v Value, config: &'v Figment) -> Self {
        Self::from(config, value)
    }
}

impl<'v> MakeDeserializer<'v> for &'v Value {
    type Args = ();

    fn make_deserializer(value: &'v Value, (): ()) -> Self {
        value
    }
}

pub struct MapDe<'v, 'f, D: MakeDeserializer<'f>> {
    iter: Iter<'v>,
    pair: Option<(&'v String, &'v Value)>,
    args: D::Args,
}

impl<'v, 'f, D: MakeDeserializer<'f>> MapDe<'v, 'f, D> {
    pub fn new(map: &'v Dict, args: D::Args) -> Self {
        MapDe { iter: map.iter(), pair: None, args }
    }
}

impl<'v: 'f, 'f, 'de, D> de::MapAccess<'de> for MapDe<'v, 'f, D>
    where D: MakeDeserializer<'f> + Deserializer<'de, Error = Error>,
{
    type Error = Error;

    fn next_key_seed<K>(&mut self, seed: K) -> Result<Option<K::Value>>
        where K: de::DeserializeSeed<'de>
    {
        if let Some((k, v)) = self.iter.next() {
            let result = seed.deserialize(k.as_str().into_deserializer())
                .map_err(|e: Error| e.at(v).prefixed([k]))
                .map(Some);

            self.pair = Some((k, v));
            result
        } else {
            Ok(None)
        }
    }

    fn next_value_seed<V>(&mut self, seed: V) -> Result<V::Value>
        where V: de::DeserializeSeed<'de>
    {
        let (key, value) = self.pair.take().expect("visit_value called before visit_key");
        seed.deserialize(D::make_deserializer(value, self.args))
            .map_err(|e: Error| e.at(value).prefixed([key]))
    }
}

pub struct SeqDe<'v, 'f, D: MakeDeserializer<'f>> {
    iter: std::iter::Enumerate<std::slice::Iter<'v, Value>>,
    len: usize,
    args: D::Args,
}

impl<'v, 'f, D: MakeDeserializer<'f>> SeqDe<'v, 'f, D> {
    pub fn new(seq: &'v [Value], args: D::Args) -> Self {
        SeqDe { len: seq.len(), iter: seq.iter().enumerate(), args }
    }
}

impl<'v: 'f, 'f, 'de, D> de::SeqAccess<'de> for SeqDe<'v, 'f, D>
    where D: MakeDeserializer<'f> + Deserializer<'de, Error = Error>,
{
    type Error = Error;

    fn next_element_seed<T>(&mut self, seed: T) -> Result<Option<T::Value>>
        where T: de::DeserializeSeed<'de>
    {
        if let Some((i, value)) = self.iter.next() {
            self.len -= 1;
            seed.deserialize(D::make_deserializer(value, self.args))
                .map_err(|e: Error| e.at(value).prefixed([i.to_string()]))
                .map(Some)
        } else {
            Ok(None)
        }
    }

    fn size_hint(&self) -> Option<usize> {
        Some(self.len)
    }
}

impl<'de> Deserializer<'de> for &Value {
    type Error = Error;

    fn deserialize_any<V>(self, v: V) -> Result<V::Value>
        where V: de::Visitor<'de>
    {
        use Value::*;
        let result = match *self {
            String(_, ref s) => v.visit_str(s),
            Char(_, c) => v.visit_char(c),
            Bool(_, b) => v.visit_bool(b),
            Num(_, n) => n.deserialize_any(v),
            Empty(_, e) => e.deserialize_any(v),
            Dict(_, ref map) => v.visit_map(MapDe::<&Value>::new(map, ())),
            Array(_, ref seq) => v.visit_seq(SeqDe::<&Value>::new(seq, ())),
        };

        result.map_err(|e: Error| e.at(self))
    }

    fn deserialize_option<V>(self, visitor: V) -> Result<V::Value>
        where V: Visitor<'de>
    {
        let result = match self {
            Value::Empty(_, val) => val.deserialize_any(visitor),
            _ => visitor.visit_some(self),
        };

        result.map_err(|e: Error| e.at(self))
    }

    fn deserialize_enum<V: Visitor<'de>>(
        self,
        _: &'static str,
        _: &'static [&'static str],
        v: V,
    ) -> Result<V::Value> {
        use serde::de::value::MapAccessDeserializer;

        let result = match self {
            Value::String(_, s) => v.visit_enum((&**s).into_deserializer()),
            Value::Dict(_, ref map) => {
                let map_access = MapDe::<&Value>::new(map, ());
                v.visit_enum(MapAccessDeserializer::new(map_access))
            }
            Value::Num(_, n) if n.to_u32().is_some() => {
                let tag = n.to_u32().unwrap();
                v.visit_enum(tag.into_deserializer())
            }
            _ => self.deserialize_any(v)
        };

        result.map_err(|e: Error| e.at(self))
    }

    fn deserialize_newtype_struct<V: Visitor<'de>>(
        self,
        _name: &'static str,
        visitor: V,
    ) -> Result<V::Value> {
        visitor.visit_newtype_struct(self).map_err(|e: Error| e.at(self))
    }

    serde::forward_to_deserialize_any! {
        bool u8 u16 u32 u64 i8 i16 i32 i64 f32 f64 char str
        string seq bytes byte_buf map unit struct
        ignored_any unit_struct tuple_struct tuple identifier
    }
}

macro_rules! int_try {
    ($n:expr; $o:ty => $t:ty => $($r:tt)*) => (
        if ($n as $t as $o) == $n { return $($r)*($n as $t); }
    )
}

impl<'de> Deserializer<'de> for Num {
    type Error = Error;

    fn deserialize_any<V>(self, visitor: V) -> Result<V::Value>
        where V: de::Visitor<'de>
    {
        match self {
            Num::U8(n) => visitor.visit_u8(n),
            Num::U16(n) => visitor.visit_u16(n),
            Num::U32(n) => visitor.visit_u32(n),
            Num::U64(n) => visitor.visit_u64(n),
            Num::U128(n) => visitor.visit_u128(n),
            Num::I8(n) => visitor.visit_i8(n),
            Num::I16(n) => visitor.visit_i16(n),
            Num::I32(n) => visitor.visit_i32(n),
            Num::I64(n) => visitor.visit_i64(n),
            Num::I128(n) => visitor.visit_i128(n),
            Num::F32(n) => visitor.visit_f32(n),
            Num::F64(n) => visitor.visit_f64(n),
            Num::ISize(n) => {
                int_try!(n; isize => i8 => visitor.visit_i8);
                int_try!(n; isize => i16 => visitor.visit_i16);
                int_try!(n; isize => i32 => visitor.visit_i32);
                int_try!(n; isize => i64 => visitor.visit_i64);
                int_try!(n; isize => i128 => visitor.visit_i128);
                Err(Kind::ISizeOutOfRange(n).into())
            }
            Num::USize(n) => {
                int_try!(n; usize => u8 => visitor.visit_u8);
                int_try!(n; usize => u16 => visitor.visit_u16);
                int_try!(n; usize => u32 => visitor.visit_u32);
                int_try!(n; usize => u64 => visitor.visit_u64);
                int_try!(n; usize => u128 => visitor.visit_u128);
                Err(Kind::USizeOutOfRange(n).into())
            }
        }
    }

    serde::forward_to_deserialize_any! {
        bool u8 u16 u32 u64 i8 i16 i32 i64 f32 f64 char str string seq enum
        bytes byte_buf map struct unit newtype_struct
        ignored_any unit_struct tuple_struct tuple option identifier
    }
}

impl<'de> Deserializer<'de> for Empty {
    type Error = Error;

    fn deserialize_any<V>(self, visitor: V) -> Result<V::Value>
        where V: de::Visitor<'de>
    {
        match self {
            Empty::Unit => visitor.visit_unit(),
            Empty::None => visitor.visit_none(),
        }
    }

    serde::forward_to_deserialize_any! {
        bool u8 u16 u32 u64 i8 i16 i32 i64 f32 f64 char str string seq enum
        bytes byte_buf map struct unit newtype_struct
        ignored_any unit_struct tuple_struct tuple option identifier
    }
}

/// Marker trait for "magic" values. Primarily for use with [`Either`].
impl Value {
    const NAME: &'static str = "___figment_value";

    const FIELDS: &'static [&'static str] = &[
        "___figment_value_id", "___figment_value_value"
    ];

    fn deserialize_from<'de: 'c, 'c, V: de::Visitor<'de>, I: Interpreter>(
        de: ConfiguredValueDe<'c, I>,
        visitor: V
    ) -> Result<V::Value> {
        let mut map = Dict::new();
        map.insert(Self::FIELDS[0], de.value.tag());
        map.insert(Self::FIELDS[1], de.value.clone());
        visitor.visit_map(MapDe::<ConfiguredValueDe<I>>::new(&map, de.config))
    }
}

#[derive(Debug)]
struct RawValue(Value);

impl<'de> Deserialize<'de> for RawValue {
    fn deserialize<D: Deserializer<'de>>(de: D) -> result::Result<Self, D::Error> {
        de.deserialize_any(ValueVisitor).map(RawValue)
    }
}

impl<'de> Deserialize<'de> for Value {
    fn deserialize<D: Deserializer<'de>>(de: D) -> result::Result<Value, D::Error> {
        // Read the tag on `!Variant value` alongside its payload until
        // serde-saphyr exposes it in deserialize_any (serde-saphyr#287).
        #[cfg(feature = "yaml")]
        if std::any::type_name::<D>() == std::any::type_name::<serde_saphyr::Deserializer>() {
            let serde_saphyr::Tagged(RawValue(value), tag) = Deserialize::deserialize(de)?;
            return Ok(match tag.as_deref().and_then(|tag| tag.strip_prefix('!')) {
                Some(name) if !name.is_empty() => dict![name => value].into(),
                _ => value,
            });
        }

        // Total hack to "fingerprint" our deserializer by checking if
        // human_readable changes, which does for ours but shouldn't for others.
        let (a, b) = (de.is_human_readable(), de.is_human_readable());
        if a == b {
            de.deserialize_any(ValueVisitor)
        } else {
            de.deserialize_struct(Value::NAME, Value::FIELDS, TaggedValueVisitor)
        }
    }
}

pub struct ValueVisitor;

macro_rules! visit_fn {
    ($name:ident: $T:ty => $V:path) => (
        #[inline]
        fn $name<E: de::Error>(self, v: $T) -> result::Result<Self::Value, E> {
            Ok(v.into())
        }
    )
}

impl<'de> Visitor<'de> for ValueVisitor {
    type Value = Value;

    fn expecting(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str("any valid figment value")
    }

    visit_fn!(visit_bool: bool => Value::Bool);
    visit_fn!(visit_char: char => Value::Char);
    visit_fn!(visit_str: &str => Value::String);
    visit_fn!(visit_string: String => Value::String);

    visit_fn!(visit_u8: u8 => Num::U8);
    visit_fn!(visit_u16: u16 => Num::U16);
    visit_fn!(visit_u32: u32 => Num::U32);
    visit_fn!(visit_u64: u64 => Num::U64);
    visit_fn!(visit_u128: u128 => Num::U128);

    visit_fn!(visit_i8: i8 => Num::I8);
    visit_fn!(visit_i16: i16 => Num::I16);
    visit_fn!(visit_i32: i32 => Num::I32);
    visit_fn!(visit_i64: i64 => Num::I64);
    visit_fn!(visit_i128: i128 => Num::I128);

    visit_fn!(visit_f32: f32 => Num::F32);
    visit_fn!(visit_f64: f64 => Num::F64);

    fn visit_seq<A>(self, mut seq: A) -> result::Result<Self::Value, A::Error>
        where A: SeqAccess<'de>
    {
        let mut array: Vec<Value> = Vec::with_capacity(seq.size_hint().unwrap_or(0));
        while let Some(elem) = seq.next_element()? {
            array.push(elem);
        }

        Ok(array.into())
    }

    fn visit_map<A>(self, mut map: A) -> result::Result<Self::Value, A::Error>
        where A: MapAccess<'de>
    {
        let mut dict = Dict::new();
        while let Some(key) = map.next_key::<String>()? {
            dict.insert(key, map.next_value::<Value>()?);
        }

        Ok(dict.into())
    }

    fn visit_enum<A: de::EnumAccess<'de>>(self, data: A) -> result::Result<Self::Value, A::Error> {
        let (name, variant) = data.variant::<String>()?;
        Ok(dict![name => variant.newtype_variant::<Value>()?].into())
    }

    fn visit_none<E: de::Error>(self) -> result::Result<Self::Value, E> {
        Ok(Empty::None.into())
    }

    fn visit_some<D>(self, deserializer: D) -> result::Result<Self::Value, D::Error>
        where D: Deserializer<'de>,
    {
        deserializer.deserialize_any(self)
    }

    fn visit_unit<E: de::Error>(self) -> result::Result<Self::Value, E> {
        Ok(Empty::Unit.into())
    }
}

/// Decodes the value and tag supplied by `ConfiguredValueDe`.
struct TaggedValueVisitor;

impl<'de> Visitor<'de> for TaggedValueVisitor {
    type Value = Value;

    fn expecting(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str("a figment value with its metadata tag")
    }

    fn visit_map<A>(self, mut map: A) -> result::Result<Self::Value, A::Error>
        where A: MapAccess<'de>
    {
        let mut tag = Tag::Default;
        let mut value: Option<RawValue> = None;
        while let Some(key) = map.next_key::<String>()? {
            if key == Value::FIELDS[0] {
                tag = map.next_value()?;
            } else if key == Value::FIELDS[1] {
                value = Some(map.next_value()?);
            } else {
                map.next_value::<de::IgnoredAny>()?;
            }
        }

        let RawValue(mut value) = value.ok_or_else(|| de::Error::missing_field(Value::FIELDS[1]))?;
        value.map_tag(|t| *t = tag);
        Ok(value)
    }
}
