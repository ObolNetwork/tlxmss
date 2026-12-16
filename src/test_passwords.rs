//! Passwords of the tests, read from `vectors/test-passwords.json` rather than written into the code.

use std::fs;

use serde_json::{Map, Value};

pub(crate) fn password(name: &str) -> String {
    let text = fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/test-passwords.json"))
        .expect("vectors/test-passwords.json");
    let passwords: Map<String, Value> = serde_json::from_str(&text).expect("a JSON object");
    passwords[name].as_str().expect("a string").to_owned()
}
