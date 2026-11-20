#![cfg(feature = "yaml")]

use figment::{providers::{Yaml, YamlExtended}, value::Dict};

#[test]
fn scalar_resolution() {
    let yaml = "null: [yes, 017, 1_000, 0XFF, true, 0xff, -.inf]";
    for parse in [Yaml::from_str::<Dict>, YamlExtended::from_str] {
        let dict = parse(yaml).unwrap();
        let values = dict["null"].as_array().unwrap();
        assert_eq!(values[..4], ["yes".into(), "017".into(), "1_000".into(), "0XFF".into()]);
        assert_eq!(values[4].to_bool(), Some(true));
        assert_eq!(values[5].to_u128(), Some(255));
        assert_eq!(values[6].to_f64(), Some(f64::NEG_INFINITY));
    }
}

#[test]
fn mapping_keys() {
    let yaml = "a: 1\na: 2";
    assert_eq!(Yaml::from_str::<Dict>(yaml).unwrap()["a"].to_u128(), Some(2));
    assert!(YamlExtended::from_str::<Dict>(yaml).is_err());

    let yaml = "<<: {a: 1}";
    assert!(Yaml::from_str::<Dict>(yaml).unwrap().contains_key("<<"));
    assert_eq!(YamlExtended::from_str::<Dict>(yaml).unwrap()["a"].to_u128(), Some(1));
}
