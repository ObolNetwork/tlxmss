# Test vectors of the threshold keystore ERC

Test vectors for the "Threshold Post-Quantum Validator Keystore" ERC (`ethereum/ERCs`, `ERCS/erc-0000.md`, written
against commit `3dab0a8a`), made by tlxmss. They fill the ERC's "Test Cases" section.

There are three keys, `2-of-3/`, `3-of-4/` and `3-of-5/`, and a fourth, `sparse-3-of-4/`, for the derived trees
(below). Each has 16 leaves over two ranges, `[{"first": 0, "last": 7},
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

## Derived trees: `sparse-3-of-4/`

A 3-of-4 key that tests the ERC's "Derived trees" section, made the same way as the others, with the label prefix
`sparse-3-of-4/` in place of `{shape}/`.

- **Leaves.** `[{"first": 5, "last": 12}, {"first": 1021, "last": 1027}]`, 15 leaves. Both ranges start and end off
  a power-of-two boundary, and the second crosses 1024. Rebuilding the root needs surrogates at heights 0 to 3 and
  above, beside both ends of a range.
- **VRF.** The seed is `sparse-3-of-4/vrf-seed` and the slots are `{"first": 5, "last": 20}`. The tree doesn't start
  at slot 0.
- **Files.** `keystore-{i}-scrypt.json` (scrypt only), `cache.ssz` (58,732 bytes: 142 + 15 × 3,906) and
  `signature.json` at leaf 5, whose sibling at height 0 is a surrogate. There is also `derived.json`, with:
  - `public_parameter`;
  - every surrogate the key tree uses at heights 0 to 3, as `{level, j, value}`, `j` being the absolute node index;
  - the VRF root, its slots, and the proofs of the first and last slot (secret, then 32 siblings).

The leaf ranges, the VRF interval and the root were checked with an independent implementation written from the
ERC's text alone. That implementation is not part of these vectors. Its check covered the key root of all four
caches, the VRF roots of the two VRF keys, the surrogates and both VRF proofs.

The generator of this key is `sparse_vectors` in tlxmss's `src/erc_vectors.rs`. It uses tlxmss's dealer, with
`lean_vrf::VrfKey::pruned` for the VRF tree.

## Proposed: SSZ root of each cache

These are values for the ERC's proposed `cache.hash_tree_root`: the SSZ `hash_tree_root` of `Cache`, with the leaf
list limit `2**32`. They are not in the keystores. The header root and the root of the first leaf record were also
computed by tlxmss's `Header::hash_tree_root` and `key_hash_tree_root`, which agree. Each whole-cache root was
computed twice, by a hand-written implementation and by the `remerkleable` SSZ library with the ERC's container
definitions, which also re-encodes each file byte for byte.

| Cache | `hash_tree_root` | header root | first leaf record root |
| --- | --- | --- | --- |
| `2-of-3` | `61393fa0f5da324626cc03a5ff8cd506e79d3e487bfda26ce4e8e7a642f3b780` | `15568f3ce31b5830133fa1203518405e2202a42a01407d52a8250759d5a8cd72` | `5af462a9e54dfae070814075c3134c9f9cd2ac884ea58a1dad9f0b59ae86f258` |
| `3-of-4` | `41369a725b6d4fd05cc61e07ec0e3dadee819815692d4cd14b99e448f0a48b47` | `455659648cd3086997dbdc4e985f27992a37605d9951f592acb26a091f795719` | `f54f81747f1afd952e4df87f373bb4063561a3e5c0952541137cf406b05ae218` |
| `3-of-5` | `9c21fac084e0de2d83df659a4ed41a7a509cab59c0db30cb7e150dc608864e69` | `1f34567cb2388b3b244baa9b47708ab18d0c1fd17e6ee75d45a51ace05533183` | `deb74a3ba9d635fe2e5db72b007da90fb42bca4d8674099a11e131af1005f641` |
| `sparse-3-of-4` | `5896c6f389f726c0df2b684c75d70bd1bd72cbe09e8f3acfdfa236850dde65eb` | `522bef7e2df4cc14c73fb7e7beddb1a77df4c186e7d69eecee6196f5efa167f1` | `bd43bf494b4e315e9daed92376d3e12727eebc95f76250ba939182a8f75c9a2d` |

## Not yet covered

All vectors are positive. These cases are missing:
- portable rejects with a single change each: a wrong `cache.sha256`, a changed commitment or masked value, a header
  of another scheme or parameter set, ranges that differ from `leaves`, a wrong VRF root or interval, a missing or
  extra VRF seed, and a wrong term-seed count;
- the optional `layout` and `context` fields;
- profile-level checks against an agreed record of the key, which are outside this ERC: same ranges with another
  layout, a swapped operator index, another `context`, and other VRF metadata.

## Schema notes

The keystores satisfy the ERC's JSON schema. The ERC schema's `pubkey` and `vrf.root` patterns are now
`^[0-9a-f]{72}$`, for 36 bytes. They were written against an earlier schema whose `{64}` patterns tlxmss's
`src/keystore/schema.rs` corrects. The vectors were also checked against the schema with Python's `jsonschema` 4.23.0
(draft 7), with the schema extracted from the ERC markdown.
