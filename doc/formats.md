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
| `cache` | `{"sha256": hex, "size": bytes, "hash_tree_root": hex}` of the public cache; `hash_tree_root` (the ERC's proposed field, 32 bytes) is optional on parse, written by every export, checked by a load when present, and required by a signer-only open |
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

In step 4 the same pass computes the cache's SSZ `hash_tree_root` (below), which must equal `cache.hash_tree_root` if
the keystore has it, and the pinned root for a pinned open, whatever the keystore says.

**Signer-only open** ([`Signer::open_proved`](../src/steps.rs), `tlxmss_signer_open_proved`). A signer that never holds
the cache runs steps 1 to 3 and 5, and in place of step 4 requires a pin from the operator-signed lock and the
keystore's `cache.hash_tree_root` equal to the pinned root; a keystore without the field does not support proofs, and
the open says so. It delegates the rebuild of the key tree from the chain ends to the ceremony, where every operator
validated the full cache and signed both digests. It then takes each commitment by proof:

- round 1 needs no commitment, and marks the leaf as one whose proof the signer asks for;
- round 2 without a verified commitment is `NoCommitment` (`TLXMSS_NO_COMMITMENT`), returned before the leaf record is
  written, and marks the leaf as asked for; the caller adds the proof and retries;
- a proof is taken only for an asked-for leaf that the guard does not close, verified against the pinned root, and its
  commitment then stays fixed while the signer is open: a later proof must give the same value. An unsolicited proof
  is refused and changes nothing (no record, no floor, no memory). At most 4,096 commitments and 4,096 asked-for leaves
  are kept, oldest forgotten first; a forgotten commitment is verified again against the same root, so it cannot
  change. Across a restart nothing per leaf is kept: the pinned root, bound in the records, fixes each commitment;
- it does not combine round 2 (no rows, no Merkle levels). Combiners and the cache-holding open keep the full check.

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

**SSZ root.** `hash_tree_root(Cache)` with the ERC's list limit `2^32` (the serialization does not depend on the
limit). For `L` keys and `d = ceil(log2 L)`: the key roots `SHA256(rows_root ‖ commitment padded to 32 bytes)` form a
dense tree of depth `d` padded with zero subtrees; its top is hashed on the left with the zero-subtree roots of heights
`d` to 31, `L` is mixed in, and the root is `SHA256(header_root ‖ list_root)`. The header is generalized index 2, the
key at list position `k` (its position across the concatenated ranges, not its leaf index) is `6·2^32 + k`. The
roots of the four ERC vector caches are in `vectors/erc/README.md`, and a test checks them. An open cache keeps the
dense tree from height 1 up (32 bytes per leaf) to serve proofs without a scan.

**Commitment proof.** `commitment (18) ‖ rows_root (32) ‖ d sibling roots (32 each, bottom-up)`, exactly `50 + 32 d`
bytes: 530 for 16,952 leaves (devnet), 658 for 312,336 (three years), at most 1,074. A verifier computes `k` and `L`
from the keystore's ranges and refuses a leaf they do not cover, recomputes the header root from trusted fields (the
crate's scheme and parameter set, the ranges, the halves of `pubkey`), climbs from the key root with bit `i` of `k`
choosing the side, adds the zero subtrees, mixes in `L`, hashes with the header root and compares with the pinned
root. Any other length is refused. A proof shows that the commitment is in the cache of that root, not that the cache
is right.

## Leaf records (leaf guard)

One file `leafguard-{first}` per partition in the records directory, written whole to a temporary file, synced, renamed
and the directory synced; `leafguard.lock` holds the single-writer lock ([`src/guard.rs`](../src/guard.rs)).

| Bytes | Field |
| --- | --- |
| 8 | magic `TLXMSSLG` |
| 4 | version `0` |
| 36 | group public key |
| 32 | the signer-input digest, below |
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
(`layout::partitions`). A record of another key, signer inputs, search version, operator or partition, a bad checksum
or another size refuses to open.

The **signer-input digest** pins what fixes the codeword at each leaf across every reopen. For a keystore it is
`SHA256` over the length-prefixed fields `"tlxmss-signer-inputs-v0"`, the commitment scheme
`"ssz-cache-commitment-v0"`, the cache's `hash_tree_root` (the computed one, or the pinned one for a signer-only open),
`cache.sha256`, `cache.size` (8 bytes LE), the canonical ranges, the keystore's `layout` (empty if none) and the
randomizer search version (4 bytes LE). A signer that reads the cache and a signer-only one give the same digest for
the same key, so either may reopen the other's records: both use the commitments of the same root. A change of any
field, the search version among them, makes the records foreign, so no retry runs under a changed search. A key
opened from the files of the ceremony binds the SHA-256 of its commitments instead. The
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
