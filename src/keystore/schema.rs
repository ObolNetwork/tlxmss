//! The JSON schema of the threshold keystore ERC and a validator of the subset of JSON Schema that it uses, for the
//! tests. The validator panics on a keyword it does not know, so a schema that grows a keyword fails loudly rather
//! than passing unchecked.

use serde_json::Value;

/// The schema of the ERC's "JSON schema" section, verbatim, from `ethereum/ERCs` `ERCS/erc-0000.md` at commit
/// 3dab0a8a ("144-bit leanXMSS sizes; the cache header names its scheme and parameter set").
pub const ERC_SCHEMA_3DAB0A8A: &str = r##"{
    "$ref": "#/definitions/ThresholdKeystore",
    "definitions": {
        "ThresholdKeystore": {
            "type": "object",
            "properties": {
                "crypto": {
                    "type": "object",
                    "properties": {
                        "kdf": { "$ref": "#/definitions/Module" },
                        "checksum": { "$ref": "#/definitions/Module" },
                        "cipher": { "$ref": "#/definitions/Module" }
                    },
                    "required": ["kdf", "checksum", "cipher"]
                },
                "description": { "type": "string" },
                "scheme": { "type": "string", "enum": ["leanxmss-threshold-prawns-v0"] },
                "pubkey": { "type": "string", "pattern": "^[0-9a-f]{64}$" },
                "path": { "type": "string", "const": "" },
                "uuid": { "type": "string", "format": "uuid" },
                "version": { "type": "integer", "const": 5 },
                "threshold": { "type": "integer", "minimum": 1, "maximum": 32 },
                "operators": { "type": "integer", "minimum": 1, "maximum": 32 },
                "index": { "type": "integer", "minimum": 0, "maximum": 31 },
                "leaves": { "type": "array", "items": { "$ref": "#/definitions/Range" }, "minItems": 1, "maxItems": 16 },
                "layout": { "type": "string" },
                "vrf": {
                    "type": "object",
                    "properties": {
                        "root": { "type": "string", "pattern": "^[0-9a-f]{64}$" },
                        "slots": { "$ref": "#/definitions/Range" }
                    },
                    "required": ["root", "slots"]
                },
                "cache": {
                    "type": "object",
                    "properties": {
                        "sha256": { "type": "string", "pattern": "^[0-9a-f]{64}$" },
                        "size": { "type": "integer", "minimum": 0 }
                    },
                    "required": ["sha256", "size"]
                },
                "context": { "type": "string", "pattern": "^[0-9a-f]{64}$" }
            },
            "required": ["crypto", "scheme", "pubkey", "path", "uuid", "version", "threshold", "operators", "index",
                         "leaves", "cache"],
            "title": "ThresholdKeystore"
        },
        "Range": {
            "type": "object",
            "properties": {
                "first": { "type": "integer", "minimum": 0, "maximum": 4294967295 },
                "last": { "type": "integer", "minimum": 0, "maximum": 4294967295 }
            },
            "required": ["first", "last"]
        },
        "Module": {
            "type": "object",
            "properties": {
                "function": { "type": "string" },
                "params": { "type": "object" },
                "message": { "type": "string" }
            },
            "required": ["function", "message", "params"]
        }
    }
}"##;

/// The ERC schema with the fixes this crate proposes, and its proposed optional `cache.hash_tree_root`: `pubkey` and `vrf.root` are 40 bytes (80 hex characters),
/// as `lean_xmss::PUB_KEY_SIZE` and `lean_vrf::VRF_VALUE_LEN` have them at leanVM bindings-v0.24.0-beta.1.
pub fn fixed_schema() -> Value {
    let mut schema: Value = serde_json::from_str(ERC_SCHEMA_3DAB0A8A).unwrap();
    let properties = &mut schema["definitions"]["ThresholdKeystore"]["properties"];
    properties["pubkey"]["pattern"] = "^[0-9a-f]{80}$".into();
    properties["vrf"]["properties"]["root"]["pattern"] = "^[0-9a-f]{80}$".into();
    // The ERC's proposed `cache.hash_tree_root`, optional.
    properties["cache"]["properties"]["hash_tree_root"] =
        serde_json::json!({ "type": "string", "pattern": "^[0-9a-f]{64}$" });
    schema
}

/// The errors of `instance` against `schema`, each as `pointer: keyword`.
pub fn validate(schema: &Value, instance: &Value) -> Vec<String> {
    let mut errors = vec![];
    check(schema, schema, instance, "", &mut errors);
    errors
}

fn check(root: &Value, schema: &Value, instance: &Value, at: &str, errors: &mut Vec<String>) {
    let fail = |errors: &mut Vec<String>, keyword: &str| errors.push(format!("{at}: {keyword}"));
    for (keyword, value) in schema.as_object().expect("a schema is an object") {
        match keyword.as_str() {
            "definitions" | "title" | "properties" | "required" => {}
            "$ref" => {
                let name = value
                    .as_str()
                    .unwrap()
                    .strip_prefix("#/definitions/")
                    .expect("a local $ref");
                check(root, &root["definitions"][name], instance, at, errors);
                continue;
            }
            "type" => {
                let ok = match value.as_str().unwrap() {
                    "object" => instance.is_object(),
                    "string" => instance.is_string(),
                    "array" => instance.is_array(),
                    "integer" => instance.is_u64() || instance.is_i64(),
                    other => panic!("unknown type {other}"),
                };
                if !ok {
                    fail(errors, "type");
                }
            }
            "enum" => {
                if !value.as_array().unwrap().contains(instance) {
                    fail(errors, "enum");
                }
            }
            "const" => {
                if value != instance {
                    fail(errors, "const");
                }
            }
            "pattern" => {
                // Only the patterns `^[0-9a-f]{N}$` of this schema.
                let pattern = value.as_str().unwrap();
                let length: usize = pattern
                    .strip_prefix("^[0-9a-f]{")
                    .and_then(|rest| rest.strip_suffix("}$"))
                    .and_then(|n| n.parse().ok())
                    .unwrap_or_else(|| panic!("unknown pattern {pattern}"));
                if let Some(text) = instance.as_str()
                    && !(text.len() == length && text.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')))
                {
                    fail(errors, "pattern");
                }
            }
            "format" => {
                assert_eq!(value, "uuid", "unknown format");
                if let Some(text) = instance.as_str() {
                    let groups: Vec<&str> = text.split('-').collect();
                    let lengths: Vec<usize> = groups.iter().map(|g| g.len()).collect();
                    let hex = groups.iter().all(|g| g.bytes().all(|b| b.is_ascii_hexdigit()));
                    if lengths != [8, 4, 4, 4, 12] || !hex {
                        fail(errors, "format");
                    }
                }
            }
            "minimum" | "maximum" => {
                if let Some(number) = instance.as_f64() {
                    let bound = value.as_f64().unwrap();
                    if (keyword == "minimum" && number < bound) || (keyword == "maximum" && number > bound) {
                        fail(errors, keyword);
                    }
                }
            }
            "minItems" | "maxItems" => {
                if let Some(items) = instance.as_array() {
                    let bound = value.as_u64().unwrap() as usize;
                    if (keyword == "minItems" && items.len() < bound) || (keyword == "maxItems" && items.len() > bound)
                    {
                        fail(errors, keyword);
                    }
                }
            }
            "items" => {
                if let Some(items) = instance.as_array() {
                    for (k, item) in items.iter().enumerate() {
                        check(root, value, item, &format!("{at}/{k}"), errors);
                    }
                }
            }
            other => panic!("the validator does not know the keyword {other}"),
        }
    }
    let Some(object) = instance.as_object() else {
        return;
    };
    if let Some(required) = schema.get("required") {
        for name in required.as_array().unwrap() {
            if !object.contains_key(name.as_str().unwrap()) {
                errors.push(format!("{at}/{}: required", name.as_str().unwrap()));
            }
        }
    }
    if let Some(properties) = schema.get("properties") {
        for (name, property) in properties.as_object().unwrap() {
            if let Some(value) = object.get(name) {
                check(root, property, value, &format!("{at}/{name}"), errors);
            }
        }
    }
}
