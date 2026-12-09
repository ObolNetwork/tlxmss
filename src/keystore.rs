//! This module holds the keystore of an operator: a JSON file in the shape of ERC-2335 and ERC-8519, version 5, with
//! the scheme `tlxmss`.
//!
//! - The `crypto` section is that of ERC-8519: a `kdf` module (`scrypt` or `pbkdf2` with `hmac-sha256`, `dklen` 64),
//!   AES-256-CTR under the first half of the decryption key, and the checksum `SHA256(dk[32..64] || ciphertext)`.
//! - The secret is the operator file of the DKG (`t`, the operator number, `n` unless `n = 2t - 1`, `P`, the term seeds
//!   and the pair keys) and then the VRF seed of 32 bytes, if the key has one. It is longer than the 32-byte account
//!   seed of ERC-8519, and its length depends on `t` and `n`. It never holds the MPC keys of a ceremony.
//! - The clear fields name the key: the group public key, the threshold, the count of operators, the operator number,
//!   the VRF root and its slot count, the leaves of the key, and the SHA-256 of the public cache.
//! - `leaves` is the list of the ranges of leaves of the key, `[{"first": 0, "last": 7}, ...]`, in canonical form
//!   ([`Ranges`]). A keystore of the time before the ranges has the count of a prefix of a power of two there, such as
//!   `"leaves": 16`; it reads as `[{"first": 0, "last": 15}]`, with the cache of that time. A new keystore always has
//!   the list. The `version` stays 5, the version of ERC-8519: the type of `leaves` tells the two apart.
//! - The checksum covers only the ciphertext. A loader checks the clear fields against the secret (threshold, operator
//!   number, `P`) and against the cache (the root and the checksum of the cache), as [`crate::signer::KeyShare`] does.

use std::fs::{self, OpenOptions};
use std::io::Write;
use std::os::unix::fs::OpenOptionsExt;
use std::path::Path;

use aes::Aes256;
use ctr::cipher::{KeyIvInit, StreamCipher};
use rand::Rng;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use unicode_normalization::UnicodeNormalization;
use zeroize::{Zeroize, ZeroizeOnDrop, Zeroizing};

use crate::prawns::Operator;
use crate::ranges::Ranges;

/// The keystore version of ERC-8519.
pub const VERSION: u64 = 5;

/// The scheme of a threshold leanXMSS key share.
pub const SCHEME: &str = "tlxmss";

/// The length of the decryption key, as ERC-8519 sets it.
const DKLEN: usize = 64;

type Aes256Ctr = ctr::Ctr128BE<Aes256>;

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Module {
    pub function: String,
    pub params: Value,
    pub message: String,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Crypto {
    pub kdf: Module,
    pub checksum: Module,
    pub cipher: Module,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Keystore {
    pub crypto: Crypto,
    pub description: String,
    pub scheme: String,
    /// The group public key `root || P` in hex.
    pub pubkey: String,
    /// No ERC-8517 path derives a key share, so it is empty.
    pub path: String,
    pub uuid: String,
    pub version: u64,
    pub threshold: u32,
    pub operators: u32,
    /// The operator number, its rank among the operators.
    pub index: u32,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub vrf_root: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub vrf_slots: Option<u32>,
    /// The leaves of the key.
    pub leaves: Leaves,
    /// The SHA-256 of the public cache in hex.
    pub cache_checksum: String,
}

/// The `leaves` of a keystore: its ranges, or the count of a prefix in a keystore of the time before the ranges.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum Leaves {
    Count(u32),
    Ranges(Vec<LeafRange>),
}

/// A range of leaves of a keystore, inclusive.
#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
pub struct LeafRange {
    pub first: u32,
    pub last: u32,
}

impl Leaves {
    fn of(ranges: &Ranges) -> Leaves {
        let ranges = ranges.as_slice().iter();
        Leaves::Ranges(ranges.map(|&(first, last)| LeafRange { first, last }).collect())
    }

    /// The ranges, which must be canonical, or the prefix of a count that must be a power of two.
    pub fn ranges(&self) -> Result<Ranges, String> {
        match self {
            Leaves::Count(count) if count.is_power_of_two() => Ranges::prefix(*count),
            Leaves::Count(count) => Err(format!("the keystore leaves {count} are not a power of two")),
            Leaves::Ranges(ranges) => {
                let ranges = ranges.iter().map(|range| (range.first, range.last)).collect();
                Ranges::canonical(ranges).map_err(|error| format!("the keystore leaves: {error}"))
            }
        }
    }
}

/// The secret of a keystore, zeroed on drop. Its `Debug` shows only its lengths.
#[derive(PartialEq, Zeroize, ZeroizeOnDrop)]
pub struct Secret {
    /// The bytes of the operator file, as `Operator::bytes` gives them.
    pub operator: Vec<u8>,
    pub vrf_seed: Option<[u8; 32]>,
}

impl std::fmt::Debug for Secret {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.debug_struct("Secret")
            .field("operator", &format_args!("[{} redacted bytes]", self.operator.len()))
            .field("vrf_seed", &self.vrf_seed.as_ref().map(|_| "[redacted]"))
            .finish()
    }
}

impl Secret {
    pub fn bytes(&self) -> Zeroizing<Vec<u8>> {
        [&self.operator[..], self.vrf_seed.as_ref().map_or(&[], |seed| &seed[..])]
            .concat()
            .into()
    }

    pub fn parse(bytes: &[u8]) -> Result<Secret, String> {
        let damaged = || "the secret of the keystore is damaged".to_string();
        let (group, id, _) = Operator::header(bytes).map_err(|_| damaged())?;
        let size = Operator::size(&group, id);
        let vrf_seed = match bytes.len().checked_sub(size) {
            Some(0) => None,
            Some(32) => Some(bytes[size..].try_into().unwrap()),
            _ => return Err(damaged()),
        };
        Ok(Secret {
            operator: bytes[..size].to_vec(),
            vrf_seed,
        })
    }
}

/// The clear fields of a keystore.
#[derive(Clone, Debug, PartialEq)]
pub struct Public {
    pub pubkey: [u8; 32],
    pub threshold: u32,
    pub operators: u32,
    pub index: u32,
    /// The slot count and the root of the VRF tree.
    pub vrf: Option<(u32, [u8; 32])>,
    pub leaves: Ranges,
    pub cache_checksum: [u8; 32],
}

/// The clear fields of a keystore that combining reads, all public: the group public key, the shape, the leaves and the
/// checksum of the cache. Serde ignores every other field, `crypto` among them.
#[derive(Deserialize)]
struct ClearFields {
    version: u64,
    scheme: String,
    pubkey: String,
    threshold: u32,
    operators: u32,
    leaves: Leaves,
    cache_checksum: String,
}

/// The public fields of a keystore that a combiner takes, [`Keystore::combine_fields`].
#[derive(Clone, Debug, PartialEq)]
pub struct CombineFields {
    pub pubkey: [u8; 32],
    pub threshold: u32,
    pub operators: u32,
    pub leaves: Ranges,
    pub cache_checksum: [u8; 32],
}

/// The key derivation of a new keystore.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Kdf {
    Scrypt { log_n: u8, r: u32, p: u32 },
    Pbkdf2 { c: u32 },
}

impl Default for Kdf {
    /// The parameters of the ERC-8519 test vectors, which it calls a minimum.
    fn default() -> Kdf {
        Kdf::Scrypt { log_n: 18, r: 8, p: 1 }
    }
}

/// The password as bytes, as ERC-2335 encodes it: NFKD, without the C0, Delete and C1 control codes.
///
/// The buffer is sized before it is filled, so it never grows: a growing buffer would leave copies of the password in
/// freed memory that nothing zeroes.
pub fn encode_password(password: &str) -> Zeroizing<Vec<u8>> {
    let kept = || password.nfkd().filter(|&c| !matches!(c as u32, 0..=0x1f | 0x7f..=0x9f));
    let mut bytes = Zeroizing::new(Vec::with_capacity(kept().map(char::len_utf8).sum()));
    let mut buffer = [0; 4];
    for c in kept() {
        bytes.extend_from_slice(c.encode_utf8(&mut buffer).as_bytes());
    }
    buffer.zeroize();
    bytes
}

/// The decryption key, zeroed on drop. The scrypt and PBKDF2 crates do not zero their own working memory.
fn decryption_key(password: &[u8], kdf: &Module) -> Result<Zeroizing<[u8; DKLEN]>, String> {
    let params = &kdf.params;
    let number = |name: &str| {
        let value = params[name].as_u64().ok_or(format!("the kdf has no number {name}"))?;
        u32::try_from(value).map_err(|_| format!("the kdf has a large {name}"))
    };
    if params["dklen"].as_u64() != Some(DKLEN as u64) {
        return Err(format!("the kdf dklen must be {DKLEN}"));
    }
    let salt = params["salt"].as_str().ok_or("the kdf has no salt")?;
    let salt = hex::decode(salt).map_err(|_| "the kdf salt is not hex")?;
    let mut key = Zeroizing::new([0; DKLEN]);
    match kdf.function.as_str() {
        "scrypt" => {
            let n = number("n")?;
            if !n.is_power_of_two() || n < 2 {
                return Err("the scrypt n must be a power of two".into());
            }
            let params = scrypt::Params::new(n.trailing_zeros() as u8, number("r")?, number("p")?)
                .map_err(|error| format!("the scrypt parameters: {error}"))?;
            scrypt::scrypt(password, &salt, &params, &mut key[..]).map_err(|error| error.to_string())?;
        }
        "pbkdf2" if params["prf"] == "hmac-sha256" => {
            pbkdf2::pbkdf2_hmac::<Sha256>(password, &salt, number("c")?, &mut key[..]);
        }
        "pbkdf2" => return Err("the pbkdf2 prf must be hmac-sha256".into()),
        function => return Err(format!("unknown kdf {function}")),
    }
    Ok(key)
}

fn checksum(key: &[u8; DKLEN], ciphertext: &[u8]) -> [u8; 32] {
    Sha256::new()
        .chain_update(&key[32..])
        .chain_update(ciphertext)
        .finalize()
        .into()
}

fn apply_keystream(key: &[u8; DKLEN], iv: &[u8; 16], bytes: &mut [u8]) {
    let mut cipher = Aes256Ctr::new(key[..32].try_into().unwrap(), iv.into());
    cipher.apply_keystream(bytes);
}

/// The `crypto` section of ERC-8519 for `secret`, with a random salt and IV.
pub fn encrypt(secret: &[u8], password: &[u8], kdf: Kdf) -> Crypto {
    let rng = &mut rand::rng();
    let (salt, iv): ([u8; 32], [u8; 16]) = (rng.random(), rng.random());
    let kdf = match kdf {
        Kdf::Scrypt { log_n, r, p } => Module {
            function: "scrypt".into(),
            params: json!({"dklen": DKLEN, "n": 1u64 << log_n, "p": p, "r": r, "salt": hex::encode(salt)}),
            message: String::new(),
        },
        Kdf::Pbkdf2 { c } => Module {
            function: "pbkdf2".into(),
            params: json!({"dklen": DKLEN, "c": c, "prf": "hmac-sha256", "salt": hex::encode(salt)}),
            message: String::new(),
        },
    };
    let key = decryption_key(password, &kdf).expect("valid kdf parameters");
    let mut ciphertext = secret.to_vec();
    apply_keystream(&key, &iv, &mut ciphertext);
    Crypto {
        kdf,
        checksum: Module {
            function: "sha256".into(),
            params: json!({}),
            message: hex::encode(checksum(&key, &ciphertext)),
        },
        cipher: Module {
            function: "aes-256-ctr".into(),
            params: json!({"iv": hex::encode(iv)}),
            message: hex::encode(ciphertext),
        },
    }
}

/// The secret of an ERC-8519 `crypto` section, zeroed on drop. A wrong password and a changed ciphertext or checksum
/// fail the checksum.
pub fn decrypt(crypto: &Crypto, password: &[u8]) -> Result<Zeroizing<Vec<u8>>, String> {
    if crypto.cipher.function != "aes-256-ctr" {
        return Err(format!("unknown cipher {}", crypto.cipher.function));
    }
    if crypto.checksum.function != "sha256" {
        return Err(format!("unknown checksum {}", crypto.checksum.function));
    }
    let iv = crypto.cipher.params["iv"].as_str().and_then(|iv| hex::decode(iv).ok());
    let iv: [u8; 16] = iv
        .and_then(|iv| iv.try_into().ok())
        .ok_or("the iv is not 16 bytes of hex")?;
    let mut bytes = Zeroizing::new(hex::decode(&crypto.cipher.message).map_err(|_| "the ciphertext is not hex")?);
    let key = decryption_key(password, &crypto.kdf)?;
    if hex::encode(checksum(&key, &bytes)) != crypto.checksum.message.to_lowercase() {
        return Err("the password is wrong or the keystore is damaged".into());
    }
    apply_keystream(&key, &iv, &mut bytes);
    Ok(bytes)
}

/// A random UUID of version 4.
fn uuid() -> String {
    let mut bytes: [u8; 16] = rand::rng().random();
    bytes[6] = bytes[6] & 0x0f | 0x40;
    bytes[8] = bytes[8] & 0x3f | 0x80;
    let hex = hex::encode(bytes);
    format!(
        "{}-{}-{}-{}-{}",
        &hex[..8],
        &hex[8..12],
        &hex[12..16],
        &hex[16..20],
        &hex[20..]
    )
}

fn hex_bytes<const N: usize>(text: &str, name: &str) -> Result<[u8; N], String> {
    let bytes = hex::decode(text.strip_prefix("0x").unwrap_or(text)).ok();
    bytes
        .and_then(|bytes| bytes.try_into().ok())
        .ok_or(format!("the {name} is not {N} bytes of hex"))
}

impl Keystore {
    /// A new keystore of `secret` under `password`.
    pub fn new(secret: &Secret, public: &Public, password: &str, kdf: Kdf) -> Keystore {
        Keystore {
            crypto: encrypt(&secret.bytes(), &encode_password(password), kdf),
            description: format!(
                "operator {} of a {}-of-{} threshold leanXMSS key",
                public.index, public.threshold, public.operators
            ),
            scheme: SCHEME.into(),
            pubkey: hex::encode(public.pubkey),
            path: String::new(),
            uuid: uuid(),
            version: VERSION,
            threshold: public.threshold,
            operators: public.operators,
            index: public.index,
            vrf_root: public.vrf.map(|(_, root)| hex::encode(root)),
            vrf_slots: public.vrf.map(|(slots, _)| slots),
            leaves: Leaves::of(&public.leaves),
            cache_checksum: hex::encode(public.cache_checksum),
        }
    }

    /// Parses a keystore, and refuses another version or scheme before it reads the other fields.
    pub fn parse(json: &str) -> Result<Keystore, String> {
        let value: Value = serde_json::from_str(json).map_err(|error| format!("the keystore is not JSON: {error}"))?;
        match (value["version"].as_u64(), value["scheme"].as_str()) {
            (Some(VERSION), Some(SCHEME)) => {}
            (Some(VERSION), scheme) => return Err(format!("the keystore scheme {scheme:?} is not {SCHEME:?}")),
            (version, _) => return Err(format!("the keystore version {version:?} is not {VERSION}")),
        }
        serde_json::from_value(value).map_err(|error| format!("the keystore is damaged: {error}"))
    }

    pub fn read(path: &Path) -> Result<Keystore, String> {
        let json = fs::read_to_string(path).map_err(|error| format!("{}: {error}", path.display()))?;
        Keystore::parse(&json)
    }

    pub fn to_json(&self) -> String {
        serde_json::to_string_pretty(self).unwrap()
    }

    /// Writes the keystore to the new file `path`, readable only by its owner.
    pub fn write(&self, path: &Path) -> Result<(), String> {
        let mut file = OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o600)
            .open(path)
            .map_err(|error| format!("{}: {error}", path.display()))?;
        file.write_all(self.to_json().as_bytes())
            .and_then(|()| file.sync_all())
            .map_err(|error| error.to_string())
    }

    /// The clear fields.
    pub fn public(&self) -> Result<Public, String> {
        let vrf = match (&self.vrf_root, self.vrf_slots) {
            (Some(root), Some(slots)) => Some((slots, hex_bytes(root, "vrf_root")?)),
            (None, None) => None,
            _ => return Err("the keystore has only one of vrf_root and vrf_slots".into()),
        };
        Ok(Public {
            pubkey: hex_bytes(&self.pubkey, "pubkey")?,
            threshold: self.threshold,
            operators: self.operators,
            index: self.index,
            vrf,
            leaves: self.leaves.ranges()?,
            cache_checksum: hex_bytes(&self.cache_checksum, "cache_checksum")?,
        })
    }

    /// The clear fields that a combiner needs from a keystore or from its public part (a keystore without `crypto`),
    /// with the checks of the version and the scheme. It never reads `crypto`, which may be absent or anything.
    pub fn combine_fields(json: &str) -> Result<CombineFields, String> {
        let fields: ClearFields =
            serde_json::from_str(json).map_err(|error| format!("the keystore clear fields are damaged: {error}"))?;
        if fields.version != VERSION {
            return Err(format!("the keystore version {} is not {VERSION}", fields.version));
        }
        if fields.scheme != SCHEME {
            return Err(format!("the keystore scheme {:?} is not {SCHEME:?}", fields.scheme));
        }
        Ok(CombineFields {
            pubkey: hex_bytes(&fields.pubkey, "pubkey")?,
            threshold: fields.threshold,
            operators: fields.operators,
            leaves: fields.leaves.ranges()?,
            cache_checksum: hex_bytes(&fields.cache_checksum, "cache_checksum")?,
        })
    }

    /// The secret, after the checks of the version, the scheme and the password.
    pub fn decrypt(&self, password: &str) -> Result<Secret, String> {
        if self.version != VERSION {
            return Err(format!("the keystore version {} is not {VERSION}", self.version));
        }
        if self.scheme != SCHEME {
            return Err(format!("the keystore scheme {:?} is not {SCHEME:?}", self.scheme));
        }
        Secret::parse(&decrypt(&self.crypto, &encode_password(password))?)
    }
}

#[cfg(test)]
mod tests {
    use crate::keystore::*;
    use crate::node::store::tests::temp_dir;

    /// The scrypt and PBKDF2 test vectors of ERC-8519, which encrypt the account seed of ERC-8517 test case 0.
    const SCRYPT: &str = r#"{"crypto":{"kdf":{"function":"scrypt","params":{"dklen":64,"n":262144,"p":1,"r":8,"salt":"d4e56740f876aef8c010b86a40d5f56745a118d0906a34e69aec8c0db1cb8fa3"},"message":""},"checksum":{"function":"sha256","params":{},"message":"beacf7fc11c7cc9d51031d749e111ba5fcbd0d7afc7e4bac9d071b4deb3a1003"},"cipher":{"function":"aes-256-ctr","params":{"iv":"264daa3f303d7259501c93d997d84fe6"},"message":"418939abcc4966a0a8e8a9963704429ba647c66579fe594b08964fa5dbce5fb2"}},"description":"This is a test keystore that uses scrypt to secure the secret.","scheme":"leanxmss","pubkey":"9023e9124c4c6a0af5f47af8c4d042dcb93c2341654d727c3d8ec48199d05b04","path":"m/5326/3600/1/0/0","uuid":"8c5b9f4a-2f0e-4b6d-9a3c-1e7d5f2b8a60","version":5}"#;
    const PBKDF2: &str = r#"{"crypto":{"kdf":{"function":"pbkdf2","params":{"dklen":64,"c":262144,"prf":"hmac-sha256","salt":"d4e56740f876aef8c010b86a40d5f56745a118d0906a34e69aec8c0db1cb8fa3"},"message":""},"checksum":{"function":"sha256","params":{},"message":"a205b2c54f55e442302f1b9757abdb17e218c19ec0c507c15bcaea08022c0168"},"cipher":{"function":"aes-256-ctr","params":{"iv":"264daa3f303d7259501c93d997d84fe6"},"message":"8e4864769eed6c16d233a8f0a3ae8b273d0369f9acc79a562d171ab1b132e1b8"}},"description":"This is a test keystore that uses PBKDF2 to secure the secret.","scheme":"leanxmss","pubkey":"9023e9124c4c6a0af5f47af8c4d042dcb93c2341654d727c3d8ec48199d05b04","path":"m/5326/3600/1/0/0","uuid":"3e1f7a92-6c4d-4b8e-b5a1-9d2c0f6e7b34","version":5}"#;
    const PASSWORD: &str = "𝔱𝔢𝔰𝔱𝔭𝔞𝔰𝔰𝔴𝔬𝔯𝔡🔑";
    const SEED: &str = "78897286a417216b2c8fed7023496767bff03e25ce194c3c8123ab1a93feaed1";

    /// A cheap KDF for the tests.
    const FAST: Kdf = Kdf::Scrypt { log_n: 4, r: 8, p: 1 };

    #[test]
    fn the_crypto_section_decrypts_both_test_vectors_of_erc_8519() {
        let password = encode_password(PASSWORD);
        assert_eq!(hex::encode(&password), "7465737470617373776f7264f09f9491");
        for json in [SCRYPT, PBKDF2] {
            let value: Value = serde_json::from_str(json).unwrap();
            let crypto: Crypto = serde_json::from_value(value["crypto"].clone()).unwrap();
            assert_eq!(hex::encode(decrypt(&crypto, &password).unwrap()), SEED);
            assert_eq!(
                decrypt(&crypto, b"testpassword"),
                Err("the password is wrong or the keystore is damaged".into())
            );
        }
    }

    #[test]
    fn the_key_of_the_kdf_and_the_decrypted_secret_are_zeroed_on_drop() {
        // The types are the check: a test cannot read freed memory without undefined behaviour.
        type Derive = fn(&[u8], &Module) -> Result<Zeroizing<[u8; DKLEN]>, String>;
        let _: Derive = decryption_key;
        let _: fn(&str) -> Zeroizing<Vec<u8>> = encode_password;
        let _: fn(&Secret) -> Zeroizing<Vec<u8>> = Secret::bytes;
    }

    fn secret(vrf_seed: Option<[u8; 32]>) -> Secret {
        // Operator 1 of 2-of-3: 2 term seeds and 3 pair keys.
        let operator = [&[2, 1][..], &[7; 16], &[8; 32 * 5]].concat();
        Secret { operator, vrf_seed }
    }

    fn public() -> Public {
        Public {
            pubkey: [3; 32],
            threshold: 2,
            operators: 3,
            index: 1,
            vrf: Some((64, [4; 32])),
            leaves: Ranges::new(vec![(0, 7), (1 << 30, (1 << 30) + 7)]).unwrap(),
            cache_checksum: [5; 32],
        }
    }

    #[test]
    fn a_keystore_round_trips_through_its_file_with_scrypt_and_pbkdf2() {
        let dir = temp_dir();
        for (k, kdf) in [FAST, Kdf::Pbkdf2 { c: 1000 }].into_iter().enumerate() {
            for (secret, public) in [
                (secret(Some([6; 32])), public()),
                (secret(None), Public { vrf: None, ..public() }),
            ] {
                assert_eq!(secret.bytes().len(), 178 + 32 * secret.vrf_seed.is_some() as usize);
                let keystore = Keystore::new(&secret, &public, "a password", kdf);
                let path = dir.join(format!("keystore{k}{}.json", secret.vrf_seed.is_some()));
                keystore.write(&path).unwrap();
                let read = Keystore::read(&path).unwrap();
                assert_eq!(read, keystore);
                assert_eq!(read.public().unwrap(), public);
                assert_eq!(read.decrypt("a password").unwrap(), secret);
                // A second write does not replace the file.
                assert!(keystore.write(&path).is_err());
            }
        }
    }

    #[test]
    fn a_keystore_refuses_a_wrong_password_a_changed_ciphertext_or_checksum_another_scheme_or_version() {
        let keystore = Keystore::new(&secret(Some([6; 32])), &public(), "a password", FAST);
        let wrong = Err("the password is wrong or the keystore is damaged".to_string());
        assert_eq!(keystore.decrypt("another password"), wrong);
        // The control codes and the NFKD form do not change the password.
        assert!(keystore.decrypt("a\u{7f} password\u{1}").is_ok());
        let mut changed = keystore.clone();
        let mut ciphertext = hex::decode(&changed.crypto.cipher.message).unwrap();
        ciphertext[17] ^= 1;
        changed.crypto.cipher.message = hex::encode(ciphertext);
        assert_eq!(changed.decrypt("a password"), wrong);
        let mut changed = keystore.clone();
        changed.crypto.checksum.message = hex::encode([0; 32]);
        assert_eq!(changed.decrypt("a password"), wrong);
        let mut changed = keystore.clone();
        changed.crypto.kdf.params["dklen"] = json!(32);
        assert_eq!(changed.decrypt("a password"), Err("the kdf dklen must be 64".into()));

        let json = |change: &dyn Fn(&mut Value)| {
            let mut value = serde_json::to_value(&keystore).unwrap();
            change(&mut value);
            Keystore::parse(&value.to_string())
        };
        assert_eq!(json(&|_| {}), Ok(keystore.clone()));
        assert_eq!(
            json(&|value| value["scheme"] = json!("leanxmss")),
            Err("the keystore scheme Some(\"leanxmss\") is not \"tlxmss\"".into())
        );
        assert_eq!(
            json(&|value| value["version"] = json!(4)),
            Err("the keystore version Some(4) is not 5".into())
        );
        // An ERC-8519 keystore of a single key has another scheme.
        assert_eq!(
            Keystore::parse(SCRYPT),
            Err("the keystore scheme Some(\"leanxmss\") is not \"tlxmss\"".into())
        );
        let mut changed = keystore.clone();
        changed.scheme = "leanxmss".into();
        assert_eq!(
            changed.decrypt("a password"),
            Err("the keystore scheme \"leanxmss\" is not \"tlxmss\"".into())
        );
        let mut changed = keystore;
        changed.version = 4;
        assert_eq!(
            changed.decrypt("a password"),
            Err("the keystore version 4 is not 5".into())
        );
    }

    /// The leaves are a list of ranges; the count of a power-of-two prefix, as before the ranges, reads as that prefix.
    #[test]
    fn the_leaves_are_a_list_of_ranges_and_a_count_of_the_earlier_format_reads_as_its_prefix() {
        let keystore = Keystore::new(&secret(None), &Public { vrf: None, ..public() }, "a password", FAST);
        let value = serde_json::to_value(&keystore).unwrap();
        let ranges = json!([{"first": 0, "last": 7}, {"first": 1 << 30, "last": (1 << 30) + 7}]);
        assert_eq!(value["leaves"], ranges);
        let with = |leaves: Value| {
            let mut value = value.clone();
            value["leaves"] = leaves;
            Keystore::parse(&value.to_string())
                .and_then(|keystore| keystore.public())
                .map(|public| public.leaves)
        };
        assert_eq!(with(json!(16)), Ranges::prefix(16));
        assert_eq!(
            with(json!(12)),
            Err("the keystore leaves 12 are not a power of two".into())
        );
        assert!(with(json!([{"first": 8, "last": 9}, {"first": 0, "last": 3}])).is_err());
        assert!(with(json!([])).is_err());
        assert!(with(json!("16")).is_err());
    }

    #[test]
    fn a_uuid_has_version_4() {
        let uuid = uuid();
        assert_eq!((uuid.len(), &uuid[14..15], &uuid[8..9]), (36, "4", "-"));
        assert!(matches!(&uuid[19..20], "8" | "9" | "a" | "b"));
    }
}
