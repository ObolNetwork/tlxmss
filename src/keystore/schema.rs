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

/// The ERC schema with the fixes this crate proposes: `pubkey` and `vrf.root` are 40 bytes (80 hex characters), the
/// optional `cache.hash_tree_root`, ERC-8519's required `chain_id` and `role`, and no `context`.
pub fn fixed_schema() -> Value {
    let mut schema: Value = serde_json::from_str(ERC_SCHEMA_3DAB0A8A).unwrap();
    let properties = &mut schema["definitions"]["ThresholdKeystore"]["properties"];
    properties["pubkey"]["pattern"] = "^[0-9a-f]{80}$".into();
    properties["vrf"]["properties"]["root"]["pattern"] = "^[0-9a-f]{80}$".into();
    // The ERC's proposed `cache.hash_tree_root`, optional.
    properties["cache"]["properties"]["hash_tree_root"] =
        serde_json::json!({ "type": "string", "pattern": "^[0-9a-f]{64}$" });
    // ERC-8519's chain_id and role, under the checksum; the opaque context is gone.
    properties["chain_id"] = serde_json::json!({ "type": "integer", "minimum": 1, "maximum": 2147483647 });
    properties["role"] = serde_json::json!({ "type": "integer", "const": 0 });
    properties.as_object_mut().unwrap().remove("context");
    let required = schema["definitions"]["ThresholdKeystore"]["required"]
        .as_array_mut()
        .unwrap();
    required.extend(["chain_id".into(), "role".into()]);
    schema
}

/// The errors of `instance` against `schema`, each as `pointer: keyword`.
pub fn validate(schema: &Value, instance: &Value) -> Vec<String> {
    let mut errors = vec![];
    check(schema, schema, instance, "", &mut errors);
    errors
}

fn check(root: &Value, schema: &Value, instance: &Value, at: &str, errors: &mut Vec<String>) {
    for (keyword, value) in schema.as_object().expect("a schema is an object") {
        match keyword.as_str() {
            "definitions" | "title" | "properties" | "required" => {}
            "$ref" => check(root, resolve_ref(root, value), instance, at, errors),
            "items" => check_items(root, value, instance, at, errors),
            _ => {
                if !keyword_holds(keyword, value, instance) {
                    errors.push(format!("{at}: {keyword}"));
                }
            }
        }
    }
    check_members(root, schema, instance, at, errors);
}

fn resolve_ref<'a>(root: &'a Value, reference: &Value) -> &'a Value {
    let name = reference
        .as_str()
        .unwrap()
        .strip_prefix("#/definitions/")
        .expect("a local $ref");
    &root["definitions"][name]
}

fn check_items(root: &Value, schema: &Value, instance: &Value, at: &str, errors: &mut Vec<String>) {
    if let Some(items) = instance.as_array() {
        for (k, item) in items.iter().enumerate() {
            check(root, schema, item, &format!("{at}/{k}"), errors);
        }
    }
}

fn check_members(root: &Value, schema: &Value, instance: &Value, at: &str, errors: &mut Vec<String>) {
    let Some(object) = instance.as_object() else {
        return;
    };
    if let Some(required) = schema.get("required") {
        for name in required.as_array().unwrap() {
            let name = name.as_str().unwrap();
            if !object.contains_key(name) {
                errors.push(format!("{at}/{name}: required"));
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

/// Whether `instance` satisfies one value keyword of the schema. Keywords that don't apply to its JSON type hold.
fn keyword_holds(keyword: &str, value: &Value, instance: &Value) -> bool {
    match keyword {
        "type" => type_matches(value.as_str().unwrap(), instance),
        "enum" => value.as_array().unwrap().contains(instance),
        "const" => value == instance,
        "pattern" => instance
            .as_str()
            .is_none_or(|text| is_hex_of_length(text, pattern_length(value))),
        "format" => {
            assert_eq!(value, "uuid", "unknown format");
            instance.as_str().is_none_or(is_uuid)
        }
        "minimum" => instance.as_f64().is_none_or(|n| n >= value.as_f64().unwrap()),
        "maximum" => instance.as_f64().is_none_or(|n| n <= value.as_f64().unwrap()),
        "minItems" => instance
            .as_array()
            .is_none_or(|items| items.len() as u64 >= value.as_u64().unwrap()),
        "maxItems" => instance
            .as_array()
            .is_none_or(|items| items.len() as u64 <= value.as_u64().unwrap()),
        other => panic!("the validator does not know the keyword {other}"),
    }
}

fn type_matches(name: &str, instance: &Value) -> bool {
    match name {
        "object" => instance.is_object(),
        "string" => instance.is_string(),
        "array" => instance.is_array(),
        "integer" => instance.is_u64() || instance.is_i64(),
        other => panic!("unknown type {other}"),
    }
}

/// The length `N` of a pattern `^[0-9a-f]{N}$`, the only patterns of this schema.
fn pattern_length(pattern: &Value) -> usize {
    let pattern = pattern.as_str().unwrap();
    pattern
        .strip_prefix("^[0-9a-f]{")
        .and_then(|rest| rest.strip_suffix("}$"))
        .and_then(|n| n.parse().ok())
        .unwrap_or_else(|| panic!("unknown pattern {pattern}"))
}

fn is_hex_of_length(text: &str, length: usize) -> bool {
    text.len() == length && text.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

fn is_uuid(text: &str) -> bool {
    let groups: Vec<&str> = text.split('-').collect();
    let lengths: Vec<usize> = groups.iter().map(|g| g.len()).collect();
    lengths == [8, 4, 4, 4, 12] && groups.iter().all(|g| g.bytes().all(|b| b.is_ascii_hexdigit()))
}
