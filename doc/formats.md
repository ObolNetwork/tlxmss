# File formats, v0

tlxmss writes four kinds of files. Each has one format, **v0**, for leanXMSS at leanVM `bindings-v0.23.0`
(`N = 18`, `V = 72`, 36-byte public key and message, 1,894-byte signature). The formats change without migration
until a key runs on a public devnet; from then on they will be versioned. No reader of an earlier format is kept.

All integers are little-endian unless marked otherwise. `N = 18`, `V = 72`, `r` is the count of ranges of the key and
`n` the count of its leaves.

## Keystore (JSON)

The keystore of the threshold keystore ERC (`ethereum/ERCs`, `ERCS/erc-0000.md`, "Threshold Post-Quantum Validator
Keystore"), which has the shape of ERC-2335 and [ERC-8519](https://github.com/ethereum/ERCs/blob/master/ERCS/erc-8519.md),
version 5 ([`src/keystore.rs`](../src/keystore.rs)). Test vectors are in [`vectors/erc/`](../vectors/erc/README.md).

| Field | Value |
| --- | --- |
| `crypto` | ERC-8519: `kdf` (`scrypt`, or `pbkdf2` with `hmac-sha256`; `dklen` 64), `cipher` (`aes-256-ctr` under `dk[0..32]`), `checksum` (`SHA256(dk[32..64] ‖ ciphertext)`) |
| `description` | free text |
| `scheme` | `"leanxmss-threshold-prawns-v0"`; any other scheme is refused |
| `pubkey` | hex of the group public key `root ‖ P`, 36 bytes |
| `path` | `""` |
| `uuid` | a random UUID v4 |
| `version` | `5`, the ERC-8519 version |
| `threshold`, `operators`, `index` | `t`, `n` and the operator number |
| `leaves` | the ranges, `[{"first": 0, "last": 7}, ...]`, canonical (sorted, disjoint, adjacent ranges merged, at most 16) |
| `layout` | optional: the name and version of the leaf layout, e.g. `"gasper-v0"`, when the export knows it |
| `vrf` | optional: `{"root": hex of the 36-byte root, "slots": {"first": f, "last": l}}` of the VRF tree |
| `cache` | `{"sha256": hex, "size": bytes}` of the public cache |
| `context` | optional: 32 bytes in hex; tlxmss writes none, and its signing binds no context (the PRAWNS masks are keyed by the pair keys) |

The decrypted secret is the SSZ serialization of the ERC's `ThresholdShare`, with `MAX_TERMS = 2^16` and
`MAX_OPERATORS = 32`:

```text
class ThresholdShare(Container):
    threshold: uint8
    operators: uint8
    index: uint8
    public_parameter: Bytes18                # P
    term_seeds: List[Bytes32, MAX_TERMS]     # k_T of each held term, in canonical term order
    pair_keys: List[Bytes32, MAX_OPERATORS]  # k_{index,j}, zero at j = index
    vrf_seed: List[Bytes32, 1]               # if the key has a VRF tree
```

That is 33 bytes (the three `uint8`, `P` and three offsets), then `C(n − 1, t − 1)` term seeds, `n` pair keys and the
VRF seed: 193 + 32 bytes at 2-of-3, 257 + 32 at 3-of-4. A term is a set of `t − 1` operators; operator `i` holds every
term without `i`, in the lexicographic order of the sorted member lists (the staging `operator` file below orders them
by bit set, which differs from 3-of-5 on). The decoder takes only the canonical encoding. The secret never holds the
MPC keys of a ceremony. A combiner reads only the clear fields.

A load ([`KeyShare::from_keystore`](../src/signer.rs)) runs the ERC's Loading checks in its order:

1. `version` and `scheme`, before the KDF;
2. the share against the clear fields: `t`, `n`, `index` (and `1 ≤ t ≤ n`, `index < n`), `P` against the second half
   of `pubkey`, `C(n − 1, t − 1)` term seeds, `n` pair keys with a zero at `index`, a VRF seed exactly when `vrf` is
   there;
3. `leaves`: 1 to 16 canonical ranges;
4. the cache: its size against `cache.size`, then its header's scheme and parameter set, ranges against `leaves`, `P`
   and root against `pubkey`, and in one pass its SHA-256 against `cache.sha256` and the root that the chain ends
   rebuild;
5. the VRF root recomputed from the seed over `vrf.slots`.

## Public cache (SSZ)

The SSZ serialization of `Cache` ([`src/cache.rs`](../src/cache.rs) has the byte offsets):

```text
class Range(Container):  first: uint64, last: uint64
class Header(Container):
    scheme: ByteList[32]          # b"leanxmss-threshold-prawns-v0"
    parameter_set: ByteList[32]   # b"leanXMSS:n18:h32:w4v72T147", leanXMSS's signed context
    ranges: List[Range, 16]
    public_parameter: Bytes18     # P
    root: Bytes18
class Key(Container):             # 3,906 bytes
    rows: Vector[Vector[Bytes18, 3], 72]  # per chain y_1 ^ F(X_1), y_2 ^ F(X_2), y_3
    commitment: Bytes18           # c_e = Th(P, ADRSc(17, e, 0, 0), F(A_rnd(e)))
class Cache(Container):
    header: Header                # 102 + 16 r bytes
    keys: List[Key, 2^31]         # range by range, in leaf order; the ERC writes the limit 2^32
```

The keys start at byte `110 + 16 r`; the key of leaf `e` is at `110 + 16 r + 3906 · offset(e)`. This is the ERC's
`Cache` (`LeafRange`, `CacheHeader` and `CacheLeaf` there). A load runs step 4 above. All operators write the same
bytes.

## Leaf records (leaf guard)

One file `leafguard-{first}` per partition in the records directory, written whole to a temporary file, synced, renamed
and the directory synced; `leafguard.lock` holds the single-writer lock ([`src/guard.rs`](../src/guard.rs)).

| Bytes | Field |
| --- | --- |
| 8 | magic `TLXMSSLG` |
| 4 | version `0` |
| 36 | group public key |
| 32 | SHA-256 of the cache the signer opened (the pinned one for a pinned open) |
| 4 | version of the randomizer search (`wots::GRIND_VERSION`) |
| 4, 4, 4 | operator index, first and last leaf of the partition |
| 1 | state: 0 enabled, 1 pending (awaits its recovery fence), 2 exhausted |
| 4 | floor, the recovery cursor (up to the partition's exclusive end) |
| 4 | base of the window |
| 8 | used bits of the 64 leaves from the base |
| 1, 4, 36 | has-last, last signed leaf, its root |
| 36 × 64 | the roots of the window |
| 32 | SHA-256 of all of the above |

2,490 bytes in all, one record per partition: the key's ranges split at the regions of the layouts
(`layout::partitions`). A record of another key, cache, search version, operator or partition, a bad checksum or
another size refuses to open. The
networked signer (`tlxmss serve`) also keeps `acknowledgement{leaf}` and `certificate{leaf}` files of 36 bytes, the
root; a recovery imports the acknowledgements.

## Staging directory

The `prawns` folder of a ceremony ([`src/node/store.rs`](../src/node/store.rs)), on tmpfs or under encryption, wiped
after the export.

| File | Content |
| --- | --- |
| `operator` | DKG state, not the keystore secret: `[t, id]` at `n = 2t − 1`, else `[0x80 \| t, id, n]`; then `P` (18 bytes), the seeds of the held signing terms and the pair keys, 32 bytes each |
| `mpc_keys` | the PRSS keys of the held MPC terms, 32 bytes each, at shapes whose MPC has its own sharing; erased after the vote |
| `vrf_seed` | the 32-byte VRF seed |
| `pk` | the 36-byte public key |
| `ranges` | the canonical ranges ([`src/ranges.rs`](../src/ranges.rs)) |
| `tree` | the Merkle levels as `wots::Levels` holds them (18 bytes a node), then the rows (54 bytes a chain) and the commitments (18 bytes a key) in leaf order |
| `vrf_root` | the slot count (4 bytes) and the 36-byte root |
