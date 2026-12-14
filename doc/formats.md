# File formats, v0

tlxmss writes four kinds of files. Each has one format, **v0**, for leanXMSS at leanVM `bindings-v0.23.0`
(`N = 18`, `V = 72`, 36-byte public key and message, 1,894-byte signature). The formats change without migration
until a key runs on a public devnet; from then on they will be versioned. No reader of an earlier format is kept.

All integers are little-endian unless marked otherwise. `N = 18`, `V = 72`, `r` is the count of ranges of the key and
`n` the count of its leaves.

## Keystore (JSON)

The shape of ERC-2335 and [ERC-8519](https://github.com/ethereum/ERCs/blob/master/ERCS/erc-8519.md), version 5
([`src/keystore.rs`](../src/keystore.rs)).

| Field | Value |
| --- | --- |
| `version` | `5`, the ERC-8519 version |
| `scheme` | `"leanxmss-threshold-prawns-v0"`; any other scheme is refused |
| `crypto` | ERC-8519: `kdf` (`scrypt`, or `pbkdf2` with `hmac-sha256`; `dklen` 64), `cipher` (`aes-256-ctr` under `dk[0..32]`), `checksum` (`SHA256(dk[32..64] ‖ ciphertext)`) |
| `pubkey` | hex of the group public key `root ‖ P`, 36 bytes |
| `threshold`, `operators`, `index` | `t`, `n` and the operator number |
| `vrf_root`, `vrf_slots` | hex of the 36-byte root of the VRF tree over slots `0..vrf_slots`, if the key has one |
| `leaves` | the ranges, `[{"first": 0, "last": 7}, ...]`, canonical (sorted, disjoint, at most 16) |
| `cache_checksum` | hex of the SHA-256 of the public cache |
| `description`, `path`, `uuid` | free text, empty, a random UUID v4 |

The decrypted secret is the operator file below, then the 32-byte VRF seed if the key has one: 180 + 32 bytes at
2-of-3, 245 + 32 at 3-of-4. It never holds the MPC keys of a ceremony. A combiner reads only the clear fields.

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
    keys: List[Key, 2^31]         # range by range, in leaf order
```

The keys start at byte `110 + 16 r`; the key of leaf `e` is at `110 + 16 r + 3906 · offset(e)`. A load refuses
another scheme or parameter set, checks the SHA-256 against the keystore, rebuilds the Merkle levels from the chain
ends `y_3` and checks the root against `pubkey`. All operators write the same bytes.

## Leaf records (leaf guard)

One file `leafguard-{first}` per range in the records directory, written whole to a temporary file, synced, renamed
and the directory synced; `leafguard.lock` holds the single-writer lock ([`src/guard.rs`](../src/guard.rs)).

| Bytes | Field |
| --- | --- |
| 8 | magic `TLXMSSLG` |
| 4 | version `0` |
| 36 | group public key |
| 4, 4, 4 | operator index, first and last leaf of the range |
| 1 | pending (awaits its recovery fence) |
| 4 | base of the window |
| 8 | used bits of the 64 leaves from the base |
| 1, 4, 36 | has-last, last signed leaf, its root |
| 36 × 64 | the roots of the window |
| 32 | SHA-256 of all of the above |

2,450 bytes in all. A record of another key, operator or range, a bad checksum or another size refuses to open. The
networked signer (`tlxmss serve`) also keeps `acknowledgement{leaf}` and `certificate{leaf}` files of 36 bytes, the
root; a recovery imports the acknowledgements.

## Staging directory

The `prawns` folder of a ceremony ([`src/node/store.rs`](../src/node/store.rs)), on tmpfs or under encryption, wiped
after the export.

| File | Content |
| --- | --- |
| `operator` | `[t, id]` at `n = 2t − 1`, else `[0x80 \| t, id, n]`; then `P` (18 bytes), the seeds of the held signing terms and the pair keys, 32 bytes each |
| `mpc_keys` | the PRSS keys of the held MPC terms, 32 bytes each, at shapes whose MPC has its own sharing; erased after the vote |
| `vrf_seed` | the 32-byte VRF seed |
| `pk` | the 36-byte public key |
| `ranges` | the canonical ranges ([`src/ranges.rs`](../src/ranges.rs)) |
| `tree` | the Merkle levels as `wots::Levels` holds them (18 bytes a node), then the rows (54 bytes a chain) and the commitments (18 bytes a key) in leaf order |
| `vrf_root` | the slot count (4 bytes) and the 36-byte root |
