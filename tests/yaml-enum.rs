#![cfg(feature = "yaml")]

use serde::Deserialize;
use figment::{Figment, providers::{Format, Yaml, YamlExtended}, value::Dict};

#[derive(Deserialize, PartialEq, Debug, Clone)]
pub enum Trigger {
    Start,
    Inter { sec: u32 },
    Triple(usize, usize, usize),
    #[serde(rename = "script.end")]
    End(String),
}

#[derive(Deserialize, Debug, Clone)]
pub struct Script {
    pub triggers: Vec<Trigger>,
}

const YAML: &str = "
triggers:
  - !Start
  - !Inter
      sec: 5
  - !Inter { sec: 7, }
  - !Triple [1, 2, 3]
  - !script.end Now
";

const YAML2: &str = "
triggers:
  - Start:
  - Inter:
      sec: 5
  - !Inter { sec: 7, }
  - Triple:
    - 1
    - 2
    - 3
  - script.end: Now
";

#[test]
fn figment_yaml_deserize() {
    let figment = Figment::new().merge(Yaml::string(YAML));
    let script = figment.extract::<Script>().unwrap();
    assert_eq!(script.triggers[0], Trigger::Start);
    assert_eq!(script.triggers[1], Trigger::Inter { sec: 5 });
    assert_eq!(script.triggers[2], Trigger::Inter { sec: 7 });
    assert_eq!(script.triggers[3], Trigger::Triple(1, 2, 3));
    assert_eq!(script.triggers[4], Trigger::End("Now".into()));

    let figment = Figment::new().merge(Yaml::string(YAML2));
    let script = figment.extract::<Script>().unwrap();
    assert_eq!(script.triggers[0], Trigger::Start);
    assert_eq!(script.triggers[1], Trigger::Inter { sec: 5 });
    assert_eq!(script.triggers[2], Trigger::Inter { sec: 7 });
    assert_eq!(script.triggers[3], Trigger::Triple(1, 2, 3));
    assert_eq!(script.triggers[4], Trigger::End("Now".into()));
}

#[test]
fn merged_nested_tags() {
    let yaml = "
        base: &base { op: !Outer [!___figment_value_id 1, !!str 2] }
        copy: { <<: *base }
    ";
    let config = Figment::from(YamlExtended::string(yaml));
    let copy: Dict = config.extract_inner("copy").unwrap();
    let expected = Yaml::from_str("op: { Outer: [{ ___figment_value_id: 1 }, '2'] }").unwrap();
    assert_eq!(copy, expected);
}
