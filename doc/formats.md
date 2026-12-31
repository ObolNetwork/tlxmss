# File formats, v0

tlxmss writes four kinds of files, and moves leaf records as EIP-8559 files ([below](#interchange-eip-8559)). Each
of the four has one format, **v0**, for leanXMSS at leanVM `bindings-v0.26.0`
(5693a0f: `N = 20`, `V = 80`, 40-byte public key and message, 2,264-byte signature), which follows the
ethereum/lean-xmss spec at `627950c` and `3b90ffe`. Its keys and signatures do not interoperate with leanVM 0.24 or
earlier: the public key's halves swap, the leaf index is big-endian and the signed context changed. Nothing written
for 0.24 loads (the cache's `parameter_set` differs); a devnet on the old format uses an older tlxmss commit. The
formats change without migration until a key runs on a public devnet; from then on they will be versioned. No reader
of an earlier format is kept.

All integers are little-endian unless marked otherwise. `N = 20`, `V = 80`, `r` is the count of ranges of the key and
`n` the count of its leaves.

A public key is `P ‖ root` (20 + 20 bytes), leanVM's `LeanXmssPublicKey::to_bytes` and the lean-xmss spec's order.
A signature is leanVM's `LeanXmssSignature::to_bytes`: the leaf index as 4 bytes **big-endian**, the 20-byte
randomizer, the 80 chain values and the 32 path nodes (2,264 bytes). The message digest hashes the framed context
`leanXMSS:160-v1` ‖ `0^3` (18 bytes). These are the bytes of the standalone verifier of ethereum/lean-xmss
(`verify(bytes pk, bytes message, bytes sig)`, selector `0xde8f50a1`, 2,596 bytes of canonical calldata), which the
EIP-8483 registration contracts of ethereum/sys-asm#62 (merged at f5e68060) call. An EIP-8483 registration is
`bls_pubkey (48) ‖ xmss_pubkey (40) ‖ vrf_root (40) ‖ sweep_threshold (2, little-endian) ‖ signature (2,264)`, 2,394
bytes; its proof of possession signs `m0 ‖ 0^8` with `m0 = keccak256(keccak256("leanXMSS registration proof of
possession v1") ‖ uint256(chain_id) ‖ bls_pubkey ‖ xmss_pubkey)`. The EIP-8394 deposit proof of possession of
ethereum/EIPs#12968 (1917feab, an open draft) signs
`keccak256(keccak256("PQ validator deposit v1") ‖ uint256(chain_id) ‖ configuration) ‖ 0^8`, where `configuration` is
the SSZ `ValidatorDepositRequest` without `amount`: `xmss_pubkey (40) ‖ vrf_root (40) ‖ execution_address (20) ‖
max_effective_balance (8, little-endian gwei)`, 108 bytes
([`src/deposit.rs`](../src/deposit.rs)). The same proof serves a direct deposit (tag `0x07`, 2,380 bytes after the tag)
and a preregistration (`0x0b`, 2,372 bytes). `demo/prereg.py` writes both.

## Keystore (JSON)

The keystore of the threshold keystore ERC (`ethereum/ERCs`, `ERCS/erc-0000.md`, "Threshold Post-Quantum Validator
Keystore"), which has the shape of ERC-2335 and [ERC-8519](https://github.com/ethereum/ERCs/blob/master/ERCS/erc-8519.md),
version 5 ([`src/keystore.rs`](../src/keystore.rs)). Test vectors are in [`vectors/erc/`](../vectors/erc/README.md).

| Field | Value |
| --- | --- |
| `crypto` | ERC-8519: `kdf` (`scrypt`, or `pbkdf2` with `hmac-sha256`; `dklen` 64), `cipher` (`aes-256-ctr` under `dk[0..32]`), `checksum` (SHA-256 of ERC-8519's pre-image extended to every clear field below; see [Checksum](#checksum)) |
| `description` | free text |
| `scheme` | `"leanxmss-threshold-prawns-v0"`; any other scheme is refused |
| `pubkey` | hex of the group public key `P ‖ root`, 40 bytes |
| `path` | `""` |
| `uuid` | a random UUID v4 |
| `version` | `5`, the ERC-8519 version |
| `chain_id` | ERC-8519's: the chain the key is for, `1 ≤ chain_id < 2^31` |
| `role` | ERC-8519's: `0`, a validator; any other role is refused |
| `threshold`, `operators`, `index` | `t`, `n` and the operator number |
| `leaves` | the ranges, `[{"first": 0, "last": 7}, ...]`, canonical (sorted, disjoint, adjacent ranges merged, at most 16) |
| `layout` | optional: the name and version of the leaf layout, e.g. `"gasper-v0"`, when the export knows it |
| `vrf` | optional: `{"root": hex of the 40-byte root, "slots": {"first": f, "last": l}}` of the VRF tree |
| `cache` | `{"sha256": hex, "size": bytes, "hash_tree_root": hex}` of the public cache; `hash_tree_root` (the ERC's proposed field, 32 bytes) is optional on parse, written by every export, checked by a load when present, and required by a signer-only open |
| `origin` | optional: absent for a key ceremony, `"dealer"` for a key of `tlxmss deal` ([`src/dealer.rs`](../src/dealer.rs)); any other value is refused. Every load states the origin it expects (the unpinned opens a key ceremony's, a pin its `origin`), so a dealer's keystore never loads where a ceremony's is expected. It sits under the checksum, and the DV client binds it in its signed lock too |

### Checksum

ERC-8519 puts the public key under the checksum, so that changing a clear field needs the password. A threshold
keystore extends that to every clear field a signer pins from. `checksum.message` is `SHA256` of:

```text
DK_slice (32) | iv (16) | BE32(len(cipher_message)) | cipher_message
  | pubkey (40) | vrf_root (40; zero without vrf) | BE32(chain_id) | BE32(role)
  | BE32(threshold) | BE32(operators) | BE32(index) | BE32(vrf.slots.first) | BE32(vrf.slots.last) (zero without vrf)
  | cache.sha256 (32) | cache.hash_tree_root (32; zero if absent) | BE64(cache.size)
  | BE32(range count) | BE32(first) | BE32(last) for each range of leaves
  | BE32(len(layout)) | layout | BE32(len(origin)) | origin   (UTF-8; an absent field has length 0)
```

`DK_slice` is `decryption_key[32..64]`. The order up to `role` is ERC-8519's. The ciphertext carries its length because
a share's length depends on `t` and `n`. ERC-8519's two log lifetimes don't apply to a threshold key, whose leaves are
explicit ranges; the ranges and the VRF slots take their place. The checksum shows only that someone with the password
wrote the fields. A load still checks each field against the share and the cache.

The decrypted secret is the SSZ serialization of the ERC's `ThresholdShare`, with `MAX_TERMS = 2^16` and
`MAX_OPERATORS = 32`:

```text
class ThresholdShare(Container):
    threshold: uint8
    operators: uint8
    index: uint8
    public_parameter: Bytes20                # P
    term_seeds: List[Bytes32, MAX_TERMS]     # k_T of each held term, in canonical term order
    pair_keys: List[Bytes32, MAX_OPERATORS]  # k_{index,j}, zero at j = index
    vrf_seed: List[Bytes32, 1]               # if the key has a VRF tree
```

That is 35 bytes (the three `uint8`, `P` and three offsets), then `C(n − 1, t − 1)` term seeds, `n` pair keys and the
VRF seed: 195 + 32 bytes at 2-of-3, 259 + 32 at 3-of-4. A term is a set of `t − 1` operators; operator `i` holds every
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
validated the full cache and signed both digests. This follows the ERC's *proposed* signer-only Loading; until that is adopted it is a tlxmss profile outside the ERC's Loading steps, not ERC-conformant. It then takes each commitment by proof:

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
    parameter_set: ByteList[32]   # b"leanXMSS:160-v1:h32w4T160": the spec's context, then h, w and T
    ranges: List[Range, 16]
    public_parameter: Bytes20     # P
    root: Bytes20
class Key(Container):             # 4,820 bytes
    rows: Vector[Vector[Bytes20, 3], 80]  # per chain y_1 ^ F(X_1), y_2 ^ F(X_2), y_3
    commitment: Bytes20           # c_e = Th(P, ADRSc(17, e, 0, 0), F(A_rnd(e)))
class Cache(Container):
    header: Header                # 105 + 16 r bytes
    keys: List[Key, 2^31]         # range by range, in leaf order; the ERC writes the limit 2^32
```

The keys start at byte `113 + 16 r`; the key of leaf `e` is at `113 + 16 r + 4820 · offset(e)`. This is the ERC's
`Cache` (`LeafRange`, `CacheHeader` and `CacheLeaf` there). A load runs step 4 above. All operators write the same
bytes.

**SSZ root.** `hash_tree_root(Cache)` with the ERC's list limit `2^32` (the serialization does not depend on the
limit). For `L` keys and `d = ceil(log2 L)`: the key roots `SHA256(rows_root ‖ commitment padded to 32 bytes)` form a
dense tree of depth `d` padded with zero subtrees; its top is hashed on the left with the zero-subtree roots of heights
`d` to 31, `L` is mixed in, and the root is `SHA256(header_root ‖ list_root)`. The header is generalized index 2, the
key at list position `k` (its position across the concatenated ranges, not its leaf index) is `6·2^32 + k`. The
roots of the four ERC vector caches are in `vectors/erc/README.md`, and a test checks them. An open cache keeps the
dense tree from height 1 up (32 bytes per leaf) to serve proofs without a scan.

**Commitment proof.** `commitment (20) ‖ rows_root (32) ‖ d sibling roots (32 each, bottom-up)`, exactly `52 + 32 d`
bytes: 532 for 16,952 leaves (devnet), 660 for 312,336 (three years), at most 1,076. A verifier computes `k` and `L`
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
| 40 | group public key |
| 32 | the signer-input digest, below |
| 4 | version of the randomizer search (`wots::GRIND_VERSION`) |
| 4, 4, 4 | operator index, first and last leaf of the partition |
| 1 | state: 0 enabled, 1 pending (awaits its recovery fence), 2 exhausted |
| 4 | floor, the recovery cursor (up to the partition's exclusive end) |
| 4 | base of the window |
| 8 | used bits of the 64 leaves from the base |
| 1, 4, 40 | has-last, last signed leaf, its root |
| 40 × 64 | the roots of the window |
| 32 | SHA-256 of all of the above |

2,754 bytes in all, one record per partition: the key's ranges split at the regions of the layouts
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
networked signer (`tlxmss serve`) also keeps `acknowledgement{leaf}` and `certificate{leaf}` files of 40 bytes, the
root; a recovery imports the acknowledgements.

### The one-off record

The one-off region of a layout key (leaves 0 to 15 in `orbit-v0`, 0 to 255 in `gasper-v0`) is one partition, so one
record of the format above; the format does not change. Its leaves are fixed per kind (`layout::OneOff`):

| Leaf | One-off | Policy |
| --- | --- | --- |
| 0 | EIP-8483 registration proof of possession | canonical message: a re-sign is idempotent, another message refused |
| 1 | EIP-8394 deposit proof of possession | signed once: for a key with none, again only for the identical configuration |
| 2 | voluntary exit | canonical message: a re-sign is idempotent, another message refused |
| 3 to 15 | spare: a re-bind of the deposit proof, behind an explicit flag | the record keeps the re-bind's root like any leaf |
| 16 to 255 | spare (`gasper-v0` only), unused | refused for a layout key |

The window of 64 roots from base 0 holds every leaf from 0 to 63, so the record shows the deposit proof at leaf 1, any
re-bind and the exit. `Signer::one_off_shares` reads it: it refuses a different configuration when leaf 1 holds another
root, and a re-bind (`OneOffRequest::Rebind`) unless leaf 1 holds a different proof and no other re-bind leaf holds this
one. A
re-bind is capped at leaf 15 in both layouts: a leaf of 64 or more would slide the window past the fixed leaves and
close an unsigned exit. For a key whose keystore names a layout, the generic round 2, the C ABI and the networked
signer refuse every spare leaf (`KeyShare::check_spare`), so a re-bind needs the flag, which only the Rust API has
for now. A re-bind does not revoke the earlier proof: while the key is unused, whoever holds it can deposit or
preregister its configuration (a preregistration needs no ETH and names no payer), which then occupies the key for
good, so a re-bind only helps if the earlier proof was never published.

One-off signing is meant to run from one keystore copy with its own records, possibly on an admin box, while the
production signer keeps the duty partitions; each layout region is a separate partition either way. Sign one-offs
from the same records every time: the policy is only as good as the record it reads. Today a records directory holds
every partition of the key, so each copy keeps its own directory and uses only its share of it. The records cannot see
the chain: a tool also refuses a deposit proof when the EIP-8394 registry shows the key occupied or preregistered, or
the chain a pending deposit or a validator for it.

### Precomputed round 1 of the one-offs (`one_off_rho.json`)

`{"0x<pubkey>": {"<leaf>": "0x<rho>"}}`, pretty-printed with a final newline: `ρ_e` of every leaf of the one-off region
that the key covers (`dealer::one_off_leaves`), each checked against its commitment `c_e` before the file is written.
A deal writes it in each operator's directory (`dealer::deal_key`). A key ceremony's host writes the same bytes after
the export: it provisions the records in `one_off_records/`, runs a round 1 of a quorum for each one-off leaf over its
own transport, and calls `Signer::write_one_off_rho` (C: `tlxmss_signer_one_off_leaves`,
`tlxmss_signer_write_one_off_rho`). A first one-off then needs round 2 only. `ρ_e` is no key material, but with it a
quorum's round 2 for any message gives a signature, so only the one-off region gets it, never a duty leaf.

### Interchange (EIP-8559)

Records leave and enter tlxmss as [EIP-8559](https://github.com/ethereum/EIPs/pull/12926) files (PR #12926 at
`e279dc82`, [`src/interchange.rs`](../src/interchange.rs)): the EIP-3076 interchange format with
`interchange_format_version` `"6"` and `used_leaf_ranges` per leanXMSS public key, leaves as decimal strings, `first`
and `last` both included. `Signer::export_8559` / `import_8559`, `tlxmss_signer_export_8559` /
`tlxmss_signer_import_8559` and `tlxmss signing-protection export|import` run them. Run them only while no signer
signs from the records (the CLI takes the records' lock).

- **Chain.** The caller gives `genesis_validators_root`, which an export writes and an import must match. The
  keystore's `chain_id` doesn't stand in for it.
- **Export.** One item, `pubkey` the 40-byte group key, with the used leaves of every partition, sorted and merged:
  every leaf below the base, each used leaf of the window and the last signed leaf; a pending or exhausted partition
  whole (a pending record may be stale), so export after the fence. `signed_blocks` and `signed_attestations` are
  empty: the records hold `(leaf, root)`, no slot or epoch. The one-off leaves are part of it like any other.
- **Import.** A union with the records, never a replacement:
  - the file must have version `"6"`, the caller's `genesis_validators_root` and at least one item of the key, else
    it is refused and nothing changes (the CLI checks it against the keystore's `pubkey` before it opens the records);
    items of other keys are skipped and the ranges of all items of the key are united; unknown fields are ignored;
  - every partition that is not exhausted becomes pending (recovery level 1, as `Mode::Recover`), durably. Leaves
    outside the key's partitions are ignored, and a floor is never lowered;
  - a duty partition gets its floor raised past the highest imported leaf in it: every leaf below that floor is
    closed, gaps included. A range over a partition's last leaf exhausts it. An existing used leaf above the new floor
    keeps its root;
  - the one-off partition (below leaf `2^24`), whose leaves are fixed per kind, gets exactly the imported leaves
    marked used in its window, each with the reserved root `IMPORTED_ROOT` (`"tlxmss: EIP-8559 imported leaf, no
    root!"`, 40 bytes), which no signing takes; both rounds refuse such a leaf. A file with leaves 0 and 2 (proof of
    possession and exit) leaves the deposit proof at leaf 1 open. A leaf that already holds a root keeps it. Only an
    imported leaf above the window (64 leaves from the base) falls back to the floor;
  - the partition then waits for its fence (`raise_floor`), which keeps the imported leaves closed;
  - the file's `signed_blocks` and `signed_attestations` are counted, not kept: the validator client imports them
    into its own EIP-3076 slashing protection.
- **No per-leaf roots.** EIP-8559 has none, so an import is conservative: it marks a leaf used without being able to
  re-serve its identical signature (an identical re-sign that the record would allow is refused after an import).
  An imported used bit never holds a zero root, which would make a zero message a re-sign: it holds the reserved
  `IMPORTED_ROOT`, which round 2 refuses as a root.
- **One file per share.** `pubkey` is the group key, the same at every operator. A union of several operators'
  files only over-refuses; another operator's file in place of this share's may miss leaves this share opened.
- **Scope.** These are the leaf guard records of `steps::Signer` (`tlxmss_signer_open`). The networked signer
  (`tlxmss serve --data-dir`) keeps `acknowledgement{leaf}` files instead, which an export does not read (its
  `Mode::Resume` open needs guard records) and an import does not write; a `Mode::Recover` open of such a directory
  turns them into guard records first.
- **Interop.** A file of ethstaker-deposit-cli (branch `feat/eip-8483`, `signing_protection.py`) for a solo key with
  its proof of possession at leaf 0 imports as is: leaf 0 closes, leaves 1 and 2 stay open
  ([`vectors/eip-8559/`](../vectors/eip-8559/README.md)).

## Staging directory

The `prawns` folder of a ceremony ([`src/node/store.rs`](../src/node/store.rs)), on tmpfs or under encryption, wiped
after the export.

| File | Content |
| --- | --- |
| `operator` | DKG state, not the keystore secret: `[t, id]` at `n = 2t − 1`, else `[0x80 \| t, id, n]`; then `P` (20 bytes), the seeds of the held signing terms and the pair keys, 32 bytes each |
| `mpc_keys` | the PRSS keys of the held MPC terms, 32 bytes each, at shapes whose MPC has its own sharing; erased after the vote |
| `vrf_seed` | the 32-byte VRF seed |
| `pk` | the 40-byte public key |
| `ranges` | the canonical ranges ([`src/ranges.rs`](../src/ranges.rs)) |
| `tree` | the Merkle levels as `wots::Levels` holds them (20 bytes a node), then the rows (60 bytes a chain) and the commitments (20 bytes a key) in leaf order |
| `vrf_root` | the slot count (4 bytes) and the 40-byte root |
