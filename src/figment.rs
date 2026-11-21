use std::panic::Location;
use std::sync::Arc;

use serde::de::Deserialize;

use crate::{Profile, Provider, Metadata};
use crate::error::{Error, Result};
use crate::key::KeyPath;
use crate::value::{Value, Map, Dict, Tag, Interpreter, Strategy};
use crate::value::{ConfiguredValueDe, DefaultInterpreter, LossyInterpreter};
use crate::value::MissingFieldDeserializer;

/// Combiner of [`Provider`]s for configuration value extraction.
///
/// # Overview
///
/// A `Figment` combines providers by merging or joining their provided data.
/// The combined value or a subset of the combined value can be extracted into
/// any type that implements [`Deserialize`]. Additionally, values can be nested
/// in _profiles_, and a profile can be selected via [`Figment::select()`] for
/// extraction; the profile to be extracted can be retrieved with
/// [`Figment::profile()`] and defaults to [`Profile::Default`]. The [top-level
/// docs](crate) contain a broad overview of these topics.
///
/// ## Conflict Resolution
///
/// Conflicts arising from two providers providing values for the same key are
/// resolved via one of four strategies: [`join`], [`adjoin`], [`merge`], and
/// [`admerge`]. In general, `join` and `adjoin` prefer existing values while
/// `merge` and `admerge` prefer later values. The `ad-` strategies additionally
/// concatenate conflicting arrays whereas the non-`ad-` strategies treat arrays
/// as non-composite values.
///
/// The table below summarizes these strategies and their behavior, with the
/// column label referring to the type of the value pointed to by the
/// conflicting keys:
///
/// | Strategy    | Dictionaries   | Arrays        | All Others    |
/// |-------------|----------------|---------------|---------------|
/// | [`join`]    | Union, Recurse | Keep Existing | Keep Existing |
/// | [`adjoin`]  | Union, Recurse | Concatenate   | Keep Existing |
/// | [`merge`]   | Union, Recurse | Use Incoming  | Use Incoming  |
/// | [`admerge`] | Union, Recurse | Concatenate   | Use Incoming  |
///
/// ### Description
///
/// If both keys point to a **dictionary**, the dictionaries are always unioned,
/// irrespective of the strategy, and conflict resolution proceeds recursively
/// with each key in the union.
///
/// If both keys point to an **array**:
///
///   * `join` uses the existing value
///   * `merge` uses the incoming value
///   * `adjoin` and `admerge` concatenate the arrays
///
/// If both keys point to a **non-composite** (`String`, `Num`, etc.) or values
/// of different kinds (i.e, **array** and **num**):
///
///   * `join` and `adjoin` use the existing value
///   * `merge` and `admerge` use the incoming value
///
/// [`join`]: Figment::join()
/// [`adjoin`]: Figment::adjoin()
/// [`merge`]: Figment::merge()
/// [`admerge`]: Figment::admerge()
///
/// For examples, refer to each strategy's documentation. To apply these
/// strategies to two dictionaries directly, use [`Dict::coalesce()`].
///
/// ## Key Ordering
///
/// The order of keys in each dictionary depends on whether the
/// `preserve_order` feature is enabled.
///
/// - `preserve_order` **enabled**: keys appear in the order supplied by
///   providers; this is typically source-order. Joining or merging preserves
///   the positions of existing keys and appends new keys in the order provided.
///
/// - `preserve_order` **disabled**: keys appear in lexicographic order.
///
/// ## Extraction
///
/// The configuration or a subset thereof can be extracted from a `Figment` in
/// one of several ways:
///
///   * [`Figment::extract()`], which extracts the complete value into any `T:
///     Deserialize`.
///   * [`Figment::extract_inner()`], which extracts a subset of the value for a
///     given key path.
///   * [`Figment::find_value()`], which returns the raw, serialized [`Value`]
///     for a given key path.
///
/// A "key path" is a string of the form `a.b.c` (e.g, `item`, `item.fruits`,
/// etc.) or a collection of string components. In a string, components are
/// delimited by `.`. In a collection, each item is one component, allowing keys
/// containing `.` to be addressed. Each component is a key for the dictionary
/// of the preceding key in the path, or the root dictionary if it is the first
/// key in the path. See [`KeyPath`] for details and [`Value::find()`] for
/// examples.
///
/// ## Metadata
///
/// Every value collected by a `Figment` is accompanied by the metadata produced
/// by the value's provider. Additionally, [`Metadata::provide_location`] is set
/// by `from`, `merge` and `join` to the caller's location, and
/// [`Metadata::emitted`] is set to whether the provider emitted any values.
/// `Metadata` can be retrieved in one of several ways:
///
///   * [`Figment::metadata()`], which returns an iterator over all of the
///     metadata for all values.
///   * [`Figment::find_metadata()`], which returns the metadata for a value at
///     a given key path.
///   * [`Figment::get_metadata()`], which returns the metadata for a given
///     [`Tag`], itself retrieved via [`Tagged`] or [`Value::tag()`].
///
/// [`Tagged`]: crate::value::magic::Tagged
#[derive(Clone, Debug)]
pub struct Figment {
    pub(crate) profile: Profile,
    pub(crate) metadata: Map<Tag, Arc<Metadata>>,
    pub(crate) value: Result<Map<Profile, Dict>>,
}

impl Figment {
    /// Creates a new `Figment` with the default profile selected and no
    /// providers.
    ///
    /// ```rust
    /// use figment::Figment;
    ///
    /// let figment = Figment::new();
    /// # assert_eq!(figment.profile(), "default");
    /// assert_eq!(figment.metadata().count(), 0);
    /// ```
    pub fn new() -> Self {
        Figment {
            metadata: Map::new(),
            profile: Profile::Default,
            value: Ok(Map::new()),
        }
    }

    /// Creates a new `Figment` with the default profile selected and an initial
    /// `provider`.
    ///
    /// ```rust
    /// use figment::Figment;
    /// use figment::providers::Env;
    ///
    /// let figment = Figment::from(Env::raw());
    /// # assert_eq!(figment.profile(), "default");
    /// assert_eq!(figment.metadata().count(), 1);
    /// ```
    #[track_caller]
    pub fn from<T: Provider>(provider: T) -> Self {
        Figment::new().merge(provider)
    }

    #[track_caller]
    fn provide<T: Provider>(mut self, provider: T, strategy: Strategy) -> Self {
        if let Some(map) = provider.__metadata_map() {
            self.metadata.extend(map.iter().map(|(&tag, md)| (tag, Arc::clone(md))));
        }

        if let Some(profile) = provider.profile() {
            strategy.apply_precedence(&mut self.profile, profile);
        }

        let (mut metadata, data) = (provider.metadata(), provider.data());
        metadata.provide_location = Some(Location::caller());
        metadata.emitted = Some(matches!(&data, Ok(map) if map.values().any(|d| !d.is_empty())));

        let tag = Tag::next();
        self.metadata.insert(tag, Arc::new(metadata));
        self.value = match (data, self.value) {
            (Ok(_), e@Err(_)) => e,
            (Err(e), Ok(_)) => Err(e.provided_by(&self.metadata[&tag])),
            (Err(e), Err(prev)) => Err(e.provided_by(&self.metadata[&tag]).chain(prev)),
            (Ok(new), Ok(mut old)) => {
                for (profile, mut incoming) in new {
                    let tag = tag.for_profile(&profile);
                    for value in incoming.values_mut() {
                        value.map_tag(|t| *t = tag);
                    }

                    strategy.coalesce_dict(old.entry(profile).or_default(), incoming);
                }

                Ok(old)
            }
        };

        self
    }

    /// Joins `provider` into the current figment.
    /// See [conflict resolution](#conflict-resolution) for details.
    ///
    /// ```rust
    /// use figment::Figment;
    /// use figment::util::map;
    /// use figment::value::{Dict, Map};
    ///
    /// let figment = Figment::new()
    ///     .join(("string", "original"))
    ///     .join(("vec", vec!["item 1"]))
    ///     .join(("map", map!["string" => "inner original"]));
    ///
    /// let new_figment = Figment::new()
    ///     .join(("string", "replaced"))
    ///     .join(("vec", vec!["item 2"]))
    ///     .join(("map", map!["string" => "inner replaced", "new" => "value"]))
    ///     .join(("new", "value"));
    ///
    /// let figment = figment.join(new_figment); // **join**
    ///
    /// let string: String = figment.extract_inner("string").unwrap();
    /// assert_eq!(string, "original"); // existing value retained
    ///
    /// let vec: Vec<String> = figment.extract_inner("vec").unwrap();
    /// assert_eq!(vec, vec!["item 1"]); // existing value retained
    ///
    /// let map: Map<String, String> = figment.extract_inner("map").unwrap();
    /// assert_eq!(map, map! {
    ///     "string".into() => "inner original".into(), // existing value retained
    ///     "new".into() => "value".into(), // new key added
    /// });
    ///
    /// let new: String = figment.extract_inner("new").unwrap();
    /// assert_eq!(new, "value"); // new key added
    /// ```
    #[track_caller]
    pub fn join<T: Provider>(self, provider: T) -> Self {
        self.provide(provider, Strategy::Join)
    }

    /// Joins `provider` into the current figment while concatenating vectors.
    /// See [conflict resolution](#conflict-resolution) for details.
    ///
    /// ```rust
    /// use figment::Figment;
    /// use figment::util::map;
    /// use figment::value::{Dict, Map};
    ///
    /// let figment = Figment::new()
    ///     .join(("string", "original"))
    ///     .join(("vec", vec!["item 1"]))
    ///     .join(("map", map!["vec" => vec!["inner item 1"]]));
    ///
    /// let new_figment = Figment::new()
    ///     .join(("string", "replaced"))
    ///     .join(("vec", vec!["item 2"]))
    ///     .join(("map", map!["vec" => vec!["inner item 2"], "new" => vec!["value"]]))
    ///     .join(("new", "value"));
    ///
    /// let figment = figment.adjoin(new_figment); // **adjoin**
    ///
    /// let string: String = figment.extract_inner("string").unwrap();
    /// assert_eq!(string, "original"); // existing value retained
    ///
    /// let vec: Vec<String> = figment.extract_inner("vec").unwrap();
    /// assert_eq!(vec, vec!["item 1", "item 2"]); // arrays concatenated
    ///
    /// let map: Map<String, Vec<String>> = figment.extract_inner("map").unwrap();
    /// assert_eq!(map, map! {
    ///     "vec".into() => vec!["inner item 1".into(), "inner item 2".into()], // arrays concatenated
    ///     "new".into() => vec!["value".into()], // new key added
    /// });
    ///
    /// let new: String = figment.extract_inner("new").unwrap();
    /// assert_eq!(new, "value"); // new key added
    /// ```
    #[track_caller]
    pub fn adjoin<T: Provider>(self, provider: T) -> Self {
        self.provide(provider, Strategy::Adjoin)
    }

    /// Merges `provider` into the current figment.
    /// See [conflict resolution](#conflict-resolution) for details.
    ///
    /// ```rust
    /// use figment::Figment;
    /// use figment::util::map;
    /// use figment::value::{Dict, Map};
    ///
    /// let figment = Figment::new()
    ///     .join(("string", "original"))
    ///     .join(("vec", vec!["item 1"]))
    ///     .join(("map", map!["string" => "inner original"]));
    ///
    /// let new_figment = Figment::new()
    ///     .join(("string", "replaced"))
    ///     .join(("vec", vec!["item 2"]))
    ///     .join(("map", map!["string" => "inner replaced", "new" => "value"]))
    ///     .join(("new", "value"));
    ///
    /// let figment = figment.merge(new_figment); // **merge**
    ///
    /// let string: String = figment.extract_inner("string").unwrap();
    /// assert_eq!(string, "replaced"); // incoming value replaced existing
    ///
    /// let vec: Vec<String> = figment.extract_inner("vec").unwrap();
    /// assert_eq!(vec, vec!["item 2"]); // incoming value replaced existing
    ///
    /// let map: Map<String, String> = figment.extract_inner("map").unwrap();
    /// assert_eq!(map, map! {
    ///     "string".into() => "inner replaced".into(), // incoming value replaced existing
    ///     "new".into() => "value".into(), // new key added
    /// });
    ///
    /// let new: String = figment.extract_inner("new").unwrap();
    /// assert_eq!(new, "value"); // new key added
    /// ```
    #[track_caller]
    pub fn merge<T: Provider>(self, provider: T) -> Self {
        self.provide(provider, Strategy::Merge)
    }

    /// Merges `provider` into the current figment while concatenating vectors.
    /// See [conflict resolution](#conflict-resolution) for details.
    ///
    /// ```rust
    /// use figment::Figment;
    /// use figment::util::map;
    /// use figment::value::{Dict, Map};
    ///
    /// let figment = Figment::new()
    ///     .join(("string", "original"))
    ///     .join(("vec", vec!["item 1"]))
    ///     .join(("map", map!["vec" => vec!["inner item 1"]]));
    ///
    /// let new_figment = Figment::new()
    ///     .join(("string", "replaced"))
    ///     .join(("vec", vec!["item 2"]))
    ///     .join(("map", map!["vec" => vec!["inner item 2"], "new" => vec!["value"]]))
    ///     .join(("new", "value"));
    ///
    /// let figment = figment.admerge(new_figment); // **admerge**
    ///
    /// let string: String = figment.extract_inner("string").unwrap();
    /// assert_eq!(string, "replaced"); // incoming value replaced existing
    ///
    /// let vec: Vec<String> = figment.extract_inner("vec").unwrap();
    /// assert_eq!(vec, vec!["item 1", "item 2"]); // arrays concatenated
    ///
    /// let map: Map<String, Vec<String>> = figment.extract_inner("map").unwrap();
    /// assert_eq!(map, map! {
    ///     "vec".into() => vec!["inner item 1".into(), "inner item 2".into()], // arrays concatenated
    ///     "new".into() => vec!["value".into()], // new key added
    /// });
    ///
    /// let new: String = figment.extract_inner("new").unwrap();
    /// assert_eq!(new, "value"); // new key added
    /// ```
    #[track_caller]
    pub fn admerge<T: Provider>(self, provider: T) -> Self {
        self.provide(provider, Strategy::Admerge)
    }

    /// Sets the profile to extract from to `profile`.
    ///
    /// # Example
    ///
    /// ```
    /// use figment::Figment;
    ///
    /// let figment = Figment::new().select("staging");
    /// assert_eq!(figment.profile(), "staging");
    /// ```
    pub fn select<P: Into<Profile>>(mut self, profile: P) -> Self {
        self.profile = profile.into();
        self
    }

    /// Merges the selected profile with the default and global profiles.
    fn merged(&self) -> Result<Value> {
        let mut map = self.value.clone().map_err(|e| e.resolved(self))?;
        let def = map.remove(&Profile::Default).unwrap_or_default();
        let global = map.remove(&Profile::Global).unwrap_or_default();

        let selected = match map.remove(&self.profile) {
            Some(dict) => def.coalesce(dict, Strategy::Merge),
            None => def,
        };

        Ok(Value::Dict(Tag::Default, selected.coalesce(global, Strategy::Merge)))
    }

    /// Returns a new `Figment` containing only the sub-dictionaries at `key`.
    ///
    /// This "sub-figment" is a _focusing_ of `self` with the property that:
    ///
    ///   * `self.find(key + ".sub")` <=> `focused.find("sub")`
    ///
    /// In other words, all values in `self` with a key starting with `key` are
    /// in `focused` _without_ the prefix and vice-versa.
    ///
    /// # Example
    ///
    /// ```rust
    /// use figment::{Figment, providers::{Format, Toml}};
    ///
    /// figment::Jail::expect_with(|jail| {
    ///     jail.create_file("Config.toml", r#"
    ///         cat = [1, 2, 3]
    ///         dog = [4, 5, 6]
    ///
    ///         [subtree]
    ///         cat = "meow"
    ///         dog = "woof!"
    ///
    ///         [subtree.bark]
    ///         dog = true
    ///         cat = false
    ///     "#)?;
    ///
    ///     let root = Figment::from(Toml::file("Config.toml"));
    ///     assert_eq!(root.extract_inner::<Vec<u8>>("cat").unwrap(), vec![1, 2, 3]);
    ///     assert_eq!(root.extract_inner::<Vec<u8>>("dog").unwrap(), vec![4, 5, 6]);
    ///     assert_eq!(root.extract_inner::<String>("subtree.cat").unwrap(), "meow");
    ///     assert_eq!(root.extract_inner::<String>("subtree.dog").unwrap(), "woof!");
    ///
    ///     let subtree = root.focus("subtree");
    ///     assert_eq!(subtree.extract_inner::<String>("cat").unwrap(), "meow");
    ///     assert_eq!(subtree.extract_inner::<String>("dog").unwrap(), "woof!");
    ///     assert_eq!(subtree.extract_inner::<bool>("bark.cat").unwrap(), false);
    ///     assert_eq!(subtree.extract_inner::<bool>("bark.dog").unwrap(), true);
    ///
    ///     let bark = subtree.focus("bark");
    ///     assert_eq!(bark.extract_inner::<bool>("cat").unwrap(), false);
    ///     assert_eq!(bark.extract_inner::<bool>("dog").unwrap(), true);
    ///
    ///     let not_a_dict = root.focus("cat");
    ///     assert!(not_a_dict.extract_inner::<bool>("cat").is_err());
    ///     assert!(not_a_dict.extract_inner::<bool>("dog").is_err());
    ///
    ///     Ok(())
    /// });
    /// ```
    pub fn focus(&self, key: impl KeyPath) -> Self {
        fn try_focus<P: KeyPath + ?Sized>(
            figment: &Figment,
            key: &P
        ) -> Result<Map<Profile, Dict>> {
            let map = figment.value.clone().map_err(|e| e.resolved(figment))?;
            let new_map = map.into_iter()
                .filter_map(|(k, v)| {
                    let focused = Value::Dict(Tag::Default, v).find(key)?;
                    let dict = focused.into_dict()?;
                    Some((k, dict))
                })
                .collect();

            Ok(new_map)
        }

        Figment {
            profile: self.profile.clone(),
            metadata: self.metadata.clone(),
            value: try_focus(self, &key)
        }
    }

    /// Deserializes the collected value into `T`.
    ///
    /// # Example
    ///
    /// ```rust
    /// use serde::Deserialize;
    ///
    /// use figment::{Figment, providers::{Format, Toml, Json, Env}};
    ///
    /// #[derive(Debug, PartialEq, Deserialize)]
    /// struct Config {
    ///     name: String,
    ///     numbers: Option<Vec<usize>>,
    ///     debug: bool,
    /// }
    ///
    /// figment::Jail::expect_with(|jail| {
    ///     jail.create_file("Config.toml", r#"
    ///         name = "test"
    ///         numbers = [1, 2, 3, 10]
    ///     "#)?;
    ///
    ///     jail.set_env("config_name", "env-test");
    ///
    ///     jail.create_file("Config.json", r#"
    ///         {
    ///             "name": "json-test",
    ///             "debug": true
    ///         }
    ///     "#)?;
    ///
    ///     let config: Config = Figment::new()
    ///         .merge(Toml::file("Config.toml"))
    ///         .merge(Env::prefixed("CONFIG_"))
    ///         .join(Json::file("Config.json"))
    ///         .extract()?;
    ///
    ///     assert_eq!(config, Config {
    ///         name: "env-test".into(),
    ///         numbers: vec![1, 2, 3, 10].into(),
    ///         debug: true
    ///     });
    ///
    ///     Ok(())
    /// });
    /// ```
    pub fn extract<'a, T: Deserialize<'a>>(&self) -> Result<T> {
        let value = self.merged()?;
        T::deserialize(ConfiguredValueDe::<'_, DefaultInterpreter>::from(self, &value))
            .map_err(|e| e.at(&value).resolved(self))
    }

    /// As [`extract`](Figment::extract_lossy), but interpret numbers and
    /// booleans more flexibly.
    ///
    /// See [`Value::to_bool_lossy`] and [`Value::to_num_lossy`] for a full
    /// explanation of the inputs accepted.
    ///
    ///
    /// # Example
    ///
    /// ```rust
    /// use serde::Deserialize;
    ///
    /// use figment::{Figment, providers::{Format, Toml, Json, Env}};
    ///
    /// #[derive(Debug, PartialEq, Deserialize)]
    /// struct Config {
    ///     name: String,
    ///     numbers: Option<Vec<usize>>,
    ///     debug: bool,
    /// }
    ///
    /// figment::Jail::expect_with(|jail| {
    ///     jail.create_file("Config.toml", r#"
    ///         name = "test"
    ///         numbers = ["1", "2", "3", "10"]
    ///     "#)?;
    ///
    ///     jail.set_env("config_name", "env-test");
    ///
    ///     jail.create_file("Config.json", r#"
    ///         {
    ///             "name": "json-test",
    ///             "debug": "yes"
    ///         }
    ///     "#)?;
    ///
    ///     let config: Config = Figment::new()
    ///         .merge(Toml::file("Config.toml"))
    ///         .merge(Env::prefixed("CONFIG_"))
    ///         .join(Json::file("Config.json"))
    ///         .extract_lossy()?;
    ///
    ///     assert_eq!(config, Config {
    ///         name: "env-test".into(),
    ///         numbers: vec![1, 2, 3, 10].into(),
    ///         debug: true
    ///     });
    ///
    ///     Ok(())
    /// });
    /// ```
    pub fn extract_lossy<'a, T: Deserialize<'a>>(&self) -> Result<T> {
        let value = self.merged()?;
        T::deserialize(ConfiguredValueDe::<'_, LossyInterpreter>::from(self, &value))
            .map_err(|e| e.at(&value).resolved(self))
    }

    fn extract_inner_with<'a, T, I>(&self, path: impl KeyPath) -> Result<T>
        where T: Deserialize<'a>, I: Interpreter
    {
        let value = self.merged()?;
        let value = match value.lookup(&path) {
            Ok(value) => value,
            Err(value) => return T::deserialize(MissingFieldDeserializer(&path))
                .map_err(|e| e.at(&value).prefixed(path).resolved(self)),
        };

        let de = ConfiguredValueDe::<'_, I>::from(self, &value);
        T::deserialize(de).map_err(|e| e.at(&value).prefixed(path).resolved(self))
    }

    /// Deserializes the value at the `key` path in the collected value into
    /// `T`.
    ///
    /// If `key` does not exist, extracting an [`Option<T>`](Option) returns
    /// `Ok(None)`. Other types return a [`MissingField`] error.
    ///
    /// [`MissingField`]: crate::error::Kind::MissingField
    ///
    /// # Example
    ///
    /// ```rust
    /// use figment::{Figment, providers::{Format, Toml, Json}};
    ///
    /// figment::Jail::expect_with(|jail| {
    ///     jail.create_file("Config.toml", r#"
    ///         numbers = [1, 2, 3, 10]
    ///     "#)?;
    ///
    ///     jail.create_file("Config.json", r#"{ "debug": true } "#)?;
    ///
    ///     let numbers: Vec<usize> = Figment::new()
    ///         .merge(Toml::file("Config.toml"))
    ///         .join(Json::file("Config.json"))
    ///         .extract_inner("numbers")?;
    ///
    ///     assert_eq!(numbers, vec![1, 2, 3, 10]);
    ///
    ///     Ok(())
    /// });
    /// ```
    pub fn extract_inner<'a, T: Deserialize<'a>>(&self, path: impl KeyPath) -> Result<T>
    {
        self.extract_inner_with::<T, DefaultInterpreter>(path)
    }

    /// As [`extract`](Figment::extract_lossy), but interpret numbers and
    /// booleans more flexibly.
    ///
    /// See [`Value::to_bool_lossy`] and [`Value::to_num_lossy`] for a full
    /// explanation of the inputs accepted.
    ///
    /// # Example
    ///
    /// ```rust
    /// use figment::{Figment, providers::{Format, Toml, Json}};
    ///
    /// figment::Jail::expect_with(|jail| {
    ///     jail.create_file("Config.toml", r#"
    ///         numbers = ["1", "2", "3", "10"]
    ///     "#)?;
    ///
    ///     jail.create_file("Config.json", r#"{ "debug": true } "#)?;
    ///
    ///     let numbers: Vec<usize> = Figment::new()
    ///         .merge(Toml::file("Config.toml"))
    ///         .join(Json::file("Config.json"))
    ///         .extract_inner_lossy("numbers")?;
    ///
    ///     assert_eq!(numbers, vec![1, 2, 3, 10]);
    ///
    ///     Ok(())
    /// });
    /// ```
    pub fn extract_inner_lossy<'a, T: Deserialize<'a>>(&self, path: impl KeyPath) -> Result<T>
    {
        self.extract_inner_with::<T, LossyInterpreter>(path)
    }

    /// Returns an iterator over the metadata of each provider in `self`.
    ///
    /// One `Metadata` is returned for each provider added via
    /// [`Figment::from()`], [`Figment::merge()`], [`Figment::join()`], and so
    /// on, irrespective of whether the provider emitted values. For added
    /// providers that are themselves `Figment`s, the metadata of _their_
    /// providers are returned (effectively a _flat map_). Metadata is returned
    /// in the order in which providers were added to _any_ `Figment`.
    ///
    /// # Example
    ///
    /// ```rust
    /// use figment::{Figment, providers::{Format, Toml, Json}};
    ///
    /// let figment = Figment::new()
    ///     .merge(Toml::file("Config.toml"))
    ///     .join(Json::file("Config.json"));
    ///
    /// assert_eq!(figment.metadata().count(), 2);
    /// for (i, md) in figment.metadata().enumerate() {
    ///     match i {
    ///         0 => assert!(md.name.starts_with("TOML")),
    ///         1 => assert!(md.name.starts_with("JSON")),
    ///         _ => unreachable!(),
    ///     }
    /// }
    /// ```
    // In fact, the order in which they were added globally. Why? Because
    // `BTreeMap` returns values in order of keys, and we generate a new ID,
    // strictly greater than the previous, each time a new item is provided.
    // It's important that the IDs are globally unique since we allow combining
    // `Figment`s.
    pub fn metadata(&self) -> impl Iterator<Item = &Metadata> {
        self.metadata.values().map(|md| &**md)
    }

    /// Returns the selected profile.
    ///
    /// # Example
    ///
    /// ```
    /// use figment::Figment;
    ///
    /// let figment = Figment::new();
    /// assert_eq!(figment.profile(), "default");
    ///
    /// let figment = figment.select("staging");
    /// assert_eq!(figment.profile(), "staging");
    /// ```
    pub fn profile(&self) -> &Profile {
        &self.profile
    }

    /// Returns an iterator over profiles with valid configurations in this
    /// figment. **Note:** this may not include the selected profile if the
    /// selected profile has no configured values.
    ///
    /// # Example
    ///
    /// ```
    /// use figment::{Figment, providers::Serialized};
    ///
    /// let figment = Figment::new();
    /// let profiles = figment.profiles().collect::<Vec<_>>();
    /// assert_eq!(profiles.len(), 0);
    ///
    /// let figment = Figment::new()
    ///     .join(Serialized::default("key", "hi"))
    ///     .join(Serialized::default("key", "hey").profile("debug"));
    ///
    /// let mut profiles = figment.profiles().collect::<Vec<_>>();
    /// profiles.sort();
    /// assert_eq!(profiles, &["debug", "default"]);
    ///
    /// let figment = Figment::new()
    ///     .join(Serialized::default("key", "hi").profile("release"))
    ///     .join(Serialized::default("key", "hi").profile("testing"))
    ///     .join(Serialized::default("key", "hey").profile("staging"))
    ///     .select("debug");
    ///
    /// let mut profiles = figment.profiles().collect::<Vec<_>>();
    /// profiles.sort();
    /// assert_eq!(profiles, &["release", "staging", "testing"]);
    /// ```
    pub fn profiles(&self) -> impl Iterator<Item = &Profile> {
        self.value.as_ref()
            .ok()
            .map(|v| v.keys())
            .into_iter()
            .flatten()
    }

    /// Finds the value at `path` in the combined value.
    ///
    /// If there is an error evaluating the combined figment, that error is
    /// returned. Otherwise if there is a value at `path`, returns `Ok(value)`,
    /// and if there is no value at `path`, returns `Err` of kind
    /// `MissingField`.
    ///
    /// See [`Value::find()`] for details on the syntax for `path`.
    ///
    /// # Example
    ///
    /// ```rust
    /// use serde::Deserialize;
    ///
    /// use figment::{Figment, providers::{Format, Toml, Json, Env}};
    ///
    /// figment::Jail::expect_with(|jail| {
    ///     jail.create_file("Config.toml", r#"
    ///         name = "test"
    ///
    ///         [package]
    ///         name = "my-package"
    ///     "#)?;
    ///
    ///     jail.create_file("Config.json", r#"
    ///         {
    ///             "author": { "name": "Bob" }
    ///         }
    ///     "#)?;
    ///
    ///     let figment = Figment::new()
    ///         .merge(Toml::file("Config.toml"))
    ///         .join(Json::file("Config.json"));
    ///
    ///     let name = figment.find_value("name")?;
    ///     assert_eq!(name.as_str(), Some("test"));
    ///
    ///     let package_name = figment.find_value("package.name")?;
    ///     assert_eq!(package_name.as_str(), Some("my-package"));
    ///
    ///     let author_name = figment.find_value("author.name")?;
    ///     assert_eq!(author_name.as_str(), Some("Bob"));
    ///
    ///     Ok(())
    /// });
    /// ```
    pub fn find_value(&self, path: impl KeyPath) -> Result<Value> {
        self.merged()?
            .lookup(&path)
            .map_err(|value| Error::missing_field(&path).at(&value).prefixed(path).resolved(self))
    }

    /// Returns `true` if the combined figment evaluates successfully and
    /// contains a value at `path`.
    ///
    /// See [`Value::find()`] for details on the syntax for `path`.
    ///
    /// # Example
    ///
    /// ```rust
    /// use serde::Deserialize;
    ///
    /// use figment::{Figment, providers::{Format, Toml, Json, Env}};
    ///
    /// figment::Jail::expect_with(|jail| {
    ///     jail.create_file("Config.toml", r#"
    ///         name = "test"
    ///
    ///         [package]
    ///         name = "my-package"
    ///     "#)?;
    ///
    ///     jail.create_file("Config.json", r#"
    ///         {
    ///             "author": { "name": "Bob" }
    ///         }
    ///     "#)?;
    ///
    ///     let figment = Figment::new()
    ///         .merge(Toml::file("Config.toml"))
    ///         .join(Json::file("Config.json"));
    ///
    ///     assert!(figment.contains("name"));
    ///     assert!(figment.contains("package"));
    ///     assert!(figment.contains("package.name"));
    ///     assert!(figment.contains("author"));
    ///     assert!(figment.contains("author.name"));
    ///     assert!(!figment.contains("author.title"));
    ///     Ok(())
    /// });
    /// ```
    pub fn contains(&self, path: impl KeyPath) -> bool {
        matches!(self.merged(), Ok(v) if v.find_ref(path).is_some())
    }

    /// Finds the metadata for the value at `key` path. See [`Value::find()`]
    /// for details on the syntax for `key`.
    ///
    /// # Example
    ///
    /// ```rust
    /// use serde::Deserialize;
    ///
    /// use figment::{Figment, providers::{Format, Toml, Json, Env}};
    ///
    /// figment::Jail::expect_with(|jail| {
    ///     jail.create_file("Config.toml", r#" name = "test" "#)?;
    ///     jail.set_env("CONF_AUTHOR", "Bob");
    ///
    ///     let figment = Figment::new()
    ///         .merge(Toml::file("Config.toml"))
    ///         .join(Env::prefixed("CONF_").only(&["author"]));
    ///
    ///     let name_md = figment.find_metadata("name").unwrap();
    ///     assert!(name_md.name.starts_with("TOML"));
    ///
    ///     let author_md = figment.find_metadata("author").unwrap();
    ///     assert!(author_md.name.contains("CONF_"));
    ///     assert!(author_md.name.contains("environment"));
    ///
    ///     Ok(())
    /// });
    /// ```
    pub fn find_metadata(&self, key: impl KeyPath) -> Option<&Metadata> {
        self.get_metadata(self.find_value(key).ok()?.tag())
    }

    /// Returns the metadata with the given `tag` if this figment contains a
    /// value with said metadata.
    ///
    /// # Example
    ///
    /// ```rust
    /// use serde::Deserialize;
    ///
    /// use figment::{Figment, providers::{Format, Toml, Json, Env}};
    ///
    /// figment::Jail::expect_with(|jail| {
    ///     jail.create_file("Config.toml", r#" name = "test" "#)?;
    ///     jail.create_file("Config.json", r#" { "author": "Bob" } "#)?;
    ///
    ///     let figment = Figment::new()
    ///         .merge(Toml::file("Config.toml"))
    ///         .join(Json::file("Config.json"));
    ///
    ///     let name = figment.find_value("name").unwrap();
    ///     let metadata = figment.get_metadata(name.tag()).unwrap();
    ///     assert!(metadata.name.starts_with("TOML"));
    ///
    ///     let author = figment.find_value("author").unwrap();
    ///     let metadata = figment.get_metadata(author.tag()).unwrap();
    ///     assert!(metadata.name.starts_with("JSON"));
    ///
    ///     Ok(())
    /// });
    /// ```
    pub fn get_metadata(&self, tag: Tag) -> Option<&Metadata> {
        self.metadata.get(&tag).map(|md| &**md)
    }
}

impl Provider for Figment {
    fn metadata(&self) -> Metadata { Metadata::default() }

    fn data(&self) -> Result<Map<Profile, Dict>> {
        self.value.clone().map_err(|e| e.resolved(self))
    }

    fn profile(&self) -> Option<Profile> {
        Some(self.profile.clone())
    }

    fn __metadata_map(&self) -> Option<&Map<Tag, Arc<Metadata>>> {
        Some(&self.metadata)
    }
}

impl Default for Figment {
    fn default() -> Self {
        Figment::new()
    }
}

#[test]
#[cfg(test)]
fn is_send_sync() {
    fn check_for_send_sync<T: Send + Sync>() {}
    check_for_send_sync::<Figment>();
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::error::Kind;
    use crate::providers::{Env, Named, Serialized};
    use crate::value::Empty;

    #[derive(Debug, PartialEq, serde::Deserialize)]
    #[serde(transparent)]
    struct Optional(Option<String>);

    #[derive(Debug, serde::Deserialize)]
    struct Required {
        _value: String,
    }

    #[test]
    fn missing_optional_inner_is_none() {
        let figment = Figment::new();
        assert_eq!(figment.extract_inner::<Option<String>>("missing").unwrap(), None);
        assert_eq!(figment.extract_inner_lossy::<Option<String>>("missing").unwrap(), None);
        assert_eq!(figment.extract_inner::<Optional>("missing").unwrap(), Optional(None));

        for error in [
            figment.extract_inner::<String>("missing").unwrap_err(),
            figment.extract_inner::<Required>("missing").unwrap_err(),
            figment.extract_inner::<Value>("missing").unwrap_err(),
        ] {
            assert!(matches!(error.kind, Kind::MissingField(ref key) if key == "missing"));
        }

        assert!(figment.find_value("missing").unwrap_err().missing());
    }

    #[test]
    fn present_none_is_a_value() {
        let figment = Figment::from(Serialized::default("value", Option::<String>::None));
        let value = figment.extract_inner::<Value>("value").unwrap();
        assert_eq!(value.to_empty(), Some(Empty::None));
    }

    #[test]
    fn provider_errors_are_not_missing_values() {
        struct Missing;

        impl Provider for Missing {
            fn metadata(&self) -> Metadata {
                Metadata::named("missing")
            }

            fn data(&self) -> Result<Map<Profile, Dict>> {
                Err(Kind::MissingField("provider".into()).into())
            }
        }

        let error = Figment::from(Missing)
            .extract_inner::<Option<String>>("missing")
            .unwrap_err();

        assert!(matches!(error.kind, Kind::MissingField(ref key) if key == "provider"));
    }

    #[test]
    fn metadata_records_whether_provider_emitted() {
        struct Failing;

        impl Provider for Failing {
            fn metadata(&self) -> Metadata {
                Metadata::named("failing")
            }

            fn data(&self) -> Result<Map<Profile, Dict>> {
                Err("failed".into())
            }
        }

        let figment = Figment::new()
            .merge(Named::new("value", Serialized::default("key", 1)))
            .merge(Named::new("empty", Serialized::defaults(Dict::new())))
            .merge(Named::new("unset env", Env::prefixed("__FIGMENT_UNSET_PREFIX_")))
            .merge(Named::new("failing", Failing))
            .merge(Named::new("figment", Figment::from(Named::new("inner", ("key", 1)))))
            .merge(Named::new("empty figment", Figment::new()));

        let emitted: Vec<_> = figment.metadata()
            .map(|md| (md.name.as_ref(), md.emitted.unwrap()))
            .collect();

        assert_eq!(emitted, [
            ("value", true),
            ("empty", false),
            ("unset env", false),
            ("failing", false),
            ("inner", true),
            ("figment", true),
            ("empty figment", false),
        ]);

        assert_eq!(Failing.metadata().emitted, None);
    }
}
