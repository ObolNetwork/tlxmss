# Test vectors of the threshold keystore ERC

Test vectors for the "Threshold Post-Quantum Validator Keystore" ERC (`ethereum/ERCs`, `ERCS/erc-0000.md`, written
against commit `3dab0a8a`), made by tlxmss. They fill the ERC's "Test Cases" section.

There are three keys, `2-of-3/`, `3-of-4/` and `3-of-5/`. Each has 16 leaves over two ranges, `[{"first": 0, "last": 7},
{"first": 16777216, "last": 16777223}]` (leaf 0 and `2^24`). The 3-of-4 key also has a VRF tree over slots `0..=15`;
the others have none. At 3-of-5 the canonical (lexicographic) term order differs from an order by bit set, so a
loader that orders the term seeds wrongly fails that vector.

| File | Content |
| --- | --- |
| `keystore-{i}-scrypt.json` | the keystore of operator `i`, KDF scrypt with `n = 1024`, `r = 8`, `p = 1` |
| `keystore-{i}-pbkdf2.json` | the keystore of operator `i`, KDF PBKDF2-HMAC-SHA256 with `c = 1024` |
| `cache.ssz` | the public cache, the same file at every operator (62,638 bytes: 142 + 16 × 3,906) |
| `signature.json` | `pubkey`, `leaf` 0, the 36-byte `message` and the 1,894-byte `signature`, in hex |

- **Password.** The password is that of the ERC-8519 vectors, `𝔱𝔢𝔰𝔱𝔭𝔞𝔰𝔰𝔴𝔬𝔯𝔡🔑`, which ERC-2335 processing turns into
  `7465737470617373776f7264f09f9491`.
- **KDF cost.** The KDF parameters are deliberately cheap, so that a test decrypts all 24 keystores in well under a
  second. They are not a recommendation. Real keystores use at least ERC-8519's `n = 2^18` or `c = 2^18`.
- **Message.** The message is the ASCII `threshold leanXMSS ERC test vector!!`. The signature verifies with the
  unmodified leanXMSS verifier (`lean_xmss::verify` of leanVM `bindings-v0.23.0`) under `pubkey`.
- **Signing quorums.** The first `t` operators and the last `t` operators produce the same signature.

## Inputs

Every input is `SHA256("tlxmss-erc-vector/" ‖ label)`, with these labels, `{shape}` being `2-of-3`, `3-of-4` or `3-of-5`:

| Input | Label |
| --- | --- |
| seed `k_T` of term `T` | `{shape}/term/{sorted members, comma-separated}`, e.g. `3-of-4/term/0,2` |
| pair key `k_ij`, `i < j` | `{shape}/pair/{i},{j}`; `k_ji = k_ij`, and `k_ii` is zero |
| public parameter `P` | the first 18 bytes of `{shape}/public-parameter` |
| VRF seed | `3-of-4/vrf-seed` |
| salt (32 bytes) | `{shape}/operator/{i}/{kdf}/salt`, with `kdf` being `scrypt` or `pbkdf2` |
| IV (16 bytes) | the first 16 bytes of `{shape}/operator/{i}/{kdf}/iv` |
| UUID | the first 16 bytes of `{shape}/operator/{i}/{kdf}/uuid`, with the version 4 and variant bits set |

The key is then dealt in the clear from these seeds, as a trusted dealer would (`src/dealer.rs`), rather than made by
the DKG. A share has the same format either way.

## Reproducing

```sh
cargo test erc_vectors                          # checks that the files reproduce byte for byte
TLXMSS_WRITE_VECTORS=1 cargo test erc_vectors   # writes them again
```

The generator is `src/erc_vectors.rs`. It does the following:
- loads each scrypt keystore with the cache through the full loading checks;
- signs at leaf 0 with two quorums;
- verifies the signature with `lean_xmss::verify`;
- validates each keystore against the ERC's JSON schema.

## Schema notes

The keystores satisfy the ERC's JSON schema with two corrections; `src/keystore/schema.rs` holds the verbatim schema
and the corrections.

- **`pubkey` and `vrf.root`.** The schema gives both the pattern `^[0-9a-f]{64}$`. Both values are 36 bytes, so the
  pattern should be `^[0-9a-f]{72}$`. Against the verbatim schema, each keystore fails only these patterns.
- **Independent check.** The vectors were also checked against the corrected schema with Python's `jsonschema`
  4.23.0 (draft 7), with the schema extracted from the ERC markdown: the same result.
