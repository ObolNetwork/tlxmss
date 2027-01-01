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
| `cache.ssz` | the public cache, the same file at every operator (77,265 bytes: 145 + 16 × 4,820) |
| `signature.json` | `pubkey`, `leaf` 0, the 40-byte `message` and the 2,264-byte `signature` (its leaf index big-endian), in hex |

- **Password.** The password is that of the ERC-8519 vectors, `𝔱𝔢𝔰𝔱𝔭𝔞𝔰𝔰𝔴𝔬𝔯𝔡🔑`, which ERC-2335 processing turns into
  `7465737470617373776f7264f09f9491`.
- **KDF cost.** The KDF parameters are deliberately cheap, so that a test decrypts all 24 keystores in well under a
  second. They are not a recommendation. Real keystores use at least ERC-8519's `n = 2^18` or `c = 2^18`.
- **Message.** The message is the 40 ASCII bytes `threshold leanXMSS ERC test vector: 40 B`. The signature verifies with the
  unmodified leanXMSS verifier (`lean_xmss::verify` of leanVM `bindings-v0.26.0`, 5693a0f) under `pubkey` (`P ‖ root`), as do
  `verify` of ethereum/lean-xmss's `evm/xmss.py` and its EVM verifier at `3b90ffe` (below). leanVM 0.26 does not
  interoperate with 0.24 or earlier.
- **Signing quorums.** The first `t` operators and the last `t` operators produce the same signature.
- **Chain and checksum.** Every keystore has `chain_id` 1 and `role` 0. Its checksum covers the clear fields as the
  ERC's Keystore section defines it, so a loader that uses ERC-8519's shorter pre-image refuses every vector.

## Inputs

Every input is `SHA256("tlxmss-erc-vector/" ‖ label)`, with these labels, `{shape}` being `2-of-3`, `3-of-4` or `3-of-5`:

| Input | Label |
| --- | --- |
| seed `k_T` of term `T` | `{shape}/term/{sorted members, comma-separated}`, e.g. `3-of-4/term/0,2` |
| pair key `k_ij`, `i < j` | `{shape}/pair/{i},{j}`; `k_ji = k_ij`, and `k_ii` is zero |
| public parameter `P` | the first 20 bytes of `{shape}/public-parameter` |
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
- **Files.** `keystore-{i}-scrypt.json` (scrypt only), `cache.ssz` (72,445 bytes: 145 + 15 × 4,820) and
  `signature.json` at leaf 5, whose sibling at height 0 is a surrogate. There is also `derived.json`, with:
  - `public_parameter`;
  - every surrogate the key tree uses at heights 0 to 3, as `{level, j, value}`, `j` being the absolute node index;
  - the VRF root, its slots, and the proofs of the first and last slot (secret, then 32 siblings).

The leaf ranges, the VRF interval and the root were checked with an independent implementation written from the
ERC's text alone. That implementation is not part of these vectors. Its check covered the key root of all four
caches, the VRF roots of the two VRF keys, the surrogates and both VRF proofs. That check was of the bindings-v0.23.0 vectors and has
not been repeated for these.

The generator of this key is `sparse_vectors` in tlxmss's `src/erc_vectors.rs`. It uses tlxmss's dealer, with
`lean_vrf::VrfKey::pruned` for the VRF tree.

## Proposed: SSZ root of each cache

These are values for the ERC's proposed `cache.hash_tree_root`: the SSZ `hash_tree_root` of `Cache`, with the leaf
list limit `2**32`. Each keystore carries its cache's root in the optional `cache.hash_tree_root`, which the ERC's
schema allows (it has no `additionalProperties: false`). Tools MUST NOT require it, except in the ERC's proposed signer-only Loading. Each root was computed twice: by
tlxmss (`Cache::open`, `Header::hash_tree_root`, `key_hash_tree_root`) and by a hand-written Python implementation of
SSZ that reads the file bytes alone; they agree. (The `remerkleable` cross-check of the earlier bindings-v0.23.0
vectors was not repeated.)

| Cache | `hash_tree_root` | header root | first leaf record root |
| --- | --- | --- | --- |
| `2-of-3` | `017db32cf9b55ed13675d6ce5c62ec4ea01a508457218f657d797920669e7f1d` | `67467587b06aecdc25e1a8b117d2d3ab08cbff0dc5b40050d635802178e59495` | `289ccdad775d79baefd96c7424b621c2b606dcc8676abdf20f1edb06dd8991ac` |
| `3-of-4` | `f966dfeb2aa3445e5093ba149a8fb208308b0ed60f9bd6bd07b0e79ec0b44c66` | `a8e5afac9e8705b68dbcc9a74cfd27435fa7a8c982a796eb288a545167b7c184` | `0d0e5b39714d99644ffd63e416f2998ad36a20152f95d8089f921c4da456706a` |
| `3-of-5` | `2338c4ac3d562ed5839fe0c9ba9e3e9148b0f54cf5b6eb57bff4c164ed9d759c` | `770125814bfab840af671edab1b1bdc0372a9cf7ca083adf330f7199efbcd3a7` | `158c57ce25ad5c4e1dacd5f62a8c3ce773965994662e32c5ee4d63c2abe495de` |
| `sparse-3-of-4` | `72a3b6eeec9667c93fd1e2bf7b2393802300b2d70e70fd221373d82c70825905` | `328695e5d937068a4922df59d59111d6a71c2e75a7b0012f18f4bc1af3a2ee1b` | `8b80ab7c9190fcff5179e281c071545f25235a93d7be0c999fa5ca51d2473661` |

## Checked with ethereum/lean-xmss

The four `signature.json` files verify with `verify` of lean-xmss's `evm/xmss.py` at `3b90ffe` and with its EVM
verifier `evm/bytecode/leanxmss.hex` at `3b90ffe` (go-ethereum v1.17.11 `evm run` on the canonical 2,596-byte
`verify(bytes,bytes,bytes)` calldata), and with the verifier bytecode that ethereum/sys-asm#62 bundles (lean-xmss
`627950c`). The sparse vector, at leaf 5 (index bytes `00000005`), pins the byte order. Both verifiers refuse every
variant: the halves of `pubkey` swapped, the leaf index reversed, a flipped byte of the signature or the message, and
the leanVM 0.24 signatures of the same keys.

## Not yet covered

All vectors are positive. These cases are missing:
- portable rejects with a single change each: a wrong `cache.sha256`, a changed commitment or masked value, a header
  of another scheme or parameter set, ranges that differ from `leaves`, a wrong VRF root or interval, a missing or
  extra VRF seed, and a wrong term-seed count;
- the optional `layout` and `origin` fields;
- a clear field changed without resealing, which the checksum refuses;
- profile-level checks against an agreed record of the key, which are outside this ERC: same ranges with another
  layout, a swapped operator index, another `chain_id`, and other VRF metadata.

## Schema notes

The keystores satisfy the ERC's JSON schema with `pubkey` and `vrf.root` patterns of `^[0-9a-f]{80}$`, for the
40 bytes of leanVM bindings-v0.26.0, and the proposed `cache.hash_tree_root` pattern; tlxmss's
`src/keystore/schema.rs` applies them to the ERC schema it embeds (written for `{64}`). The earlier vectors were also
checked with Python's `jsonschema` 4.23.0 (draft 7); that check was not repeated for these.
