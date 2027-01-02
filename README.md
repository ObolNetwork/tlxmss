# tlxmss

**Threshold leanXMSS for distributed validators.** A cluster of operators makes one post-quantum validator key with no
trusted dealer, registers it on chain, and signs each duty together. Every signature is a standard leanXMSS
signature, which clients verify exactly as they verify a solo validator's.

![tlxmss at a glance](doc/overview.svg)

> [!WARNING]
> Experimental proof of concept: no security audit, no complete security proof. Do not use it with real funds.
> It is a research implementation. Production distributed validators may use Project Eleven's upcoming
> [Strongpoint MPC](https://research.projecteleven.com/articles/introducing-strongpoint-mpc) library, which we're
> exploring, or another implementation instead.

## TL;DR

- **Hash-only.** Key generation and signing use Keccak and nothing else: no lattices, no elliptic curves, no trusted
  setup.
- **Dealerless key generation.**
  - An honest-majority MPC (CDI05 replicated sharing) computes the one-time keys.
  - The Goyal–Song batch check makes every honest operator abort if anyone cheats.
- **Signing needs no MPC.** It uses the [PRAWNS](https://eprint.iacr.org/2026/2142) threshold PRF in two rounds. In a
  consensus-driven client such as charon, the first round rides on the QBFT COMMIT, so a duty costs one exchange after
  agreement.
- **The lean-xmss spec format.** Single-tree 160-bit leanXMSS of height 32: 20-byte values, 80 chains, target sum
  160, a 40 B public key `P ‖ root`, a 40 B message and a 2,264 B signature (a 4-byte big-endian leaf index, then
  2,260 B), signed under the context `leanXMSS:160-v1`, as in leanVM
  [`bindings-v0.26.0`](https://github.com/leanEthereum/leanVM/commit/5693a0f899bf77f02e59c567e88c8ac22302555a)
  and ethereum/lean-xmss `627950c` / `3b90ffe`. Upstream `lean_xmss::verify`, lean-xmss's Python reference and its EVM
  verifier accept every signature ([`vectors/erc/README.md`](vectors/erc/README.md)). leanVM 0.26 does not
  interoperate with 0.24 or earlier: a devnet on the old format runs an older tlxmss commit.
- **Keys cover only the leaves you use.** A key covers up to 16 ranges of leaves anywhere in the tree; everything else
  is a public surrogate. The `gasper-v0` and `orbit-v0` layouts put a validator's attestations, rare duties and one-offs in ranges of their
  own: a ~3-year key is ~2^18.25 leaves (2^18 of them attestations).

## Status

| | |
|---|---|
| **Cluster shapes** | 2-of-3, 3-of-4, 3-of-5, 4-of-6 and 4-of-7, and 5-of-7 with an accepted integrity gap (the MPC runs on its own sharing where $n \ne 2t - 1$; see [`doc/dkg.md` §4](doc/dkg.md)). Every quorum of each signs in the tests. 5-of-6 is refused. |
| **Keys** | Pruned single-tree keys over up to 16 ranges of leaves (a power-of-two prefix is one range). Deterministic DV leaf layouts, `gasper-v0` for `pq` and `orbit-v0` for `pq-orbit` ([`src/layout.rs`](src/layout.rs)), with a devnet lifetime of about 8 weeks. A VRF seed the operators draw together, so RANDAO needs no threshold round. |
| **Storage** | An ERC-2335/ERC-8519-shaped keystore (`scheme: "leanxmss-threshold-prawns-v0"`) holds the 227 B secret (2-of-3, with a VRF seed), the SSZ `ThresholdShare` of the [threshold keystore ERC](vectors/erc/README.md). A byte-identical SSZ cache of public rows, 4,820 B per leaf, can be recovered from any operator. The formats are v0: they change without migration until a key runs on a public devnet, and are versioned from then on. |
| **Interfaces** | `ThresholdSigner` (submit, then poll) for validator clients. Stateless signing steps and a C ABI ([`include/tlxmss.h`](include/tlxmss.h)) for consensus-driven clients. A transport seam, with TCP and in-memory transports. |
| **On-chain registration** | [`demo/prereg.py`](demo/prereg.py) signs the EIP-8483 proof of possession at leaf 0 and writes the 2,394 B registration calldata of ethereum/sys-asm#62 (merged at f5e68060) and the 2,596 B call of lean-xmss's standalone verifier; it signs the EIP-8394 deposit binding of ethereum/EIPs#12968 (an open draft) at leaf 1 and writes the deposit, preregister and finalize calldata ([`doc/formats.md`](doc/formats.md)). [`demo/eip8483`](demo/eip8483) ran the bindings-v0.23.0 format against sys-asm#60, which accepted it. |
| **Trusted dealer** | `tlxmss deal` (CLI, `--json`), `dealer::deal_key` and `tlxmss_deal` (C ABI) make a key alone and write for each operator the files of a ceremony's export (keystore and cache, byte-for-byte the same formats), plus the provisioned leaf records, the one-off region's round-1 values `ρ_e` and a public manifest. The keystores say `"origin": "dealer"` and load only where a dealer's key is expected ([`src/dealer.rs`](src/dealer.rs)). A dealer can sign alone for as long as it keeps the secrets: for disposable keys. A key ceremony's host leaves the same one-off files: it provisions the records, runs a round 1 of a quorum for each one-off leaf, and writes `one_off_rho.json` with `Signer::write_one_off_rho` / `tlxmss_signer_write_one_off_rho`, which checks each value against its commitment (`tlxmss_signer_one_off_leaves` lists the leaves). |
| **charon spike** | [`examples/charon-spike`](examples/charon-spike): charon's QBFT decides (root, leaf), round-1 shares ride on COMMITs, then one round-2 exchange. 2-of-3 and 3-of-4, with crash and Byzantine tests. |
| **Signing cost** | At bindings-v0.26.0, per signature at 3-of-4: a signer's round-2 shares for one quorum take about 18 ms of CPU at the median (with its durable leaf record), combining from public data about 9 ms, and verifying 28 µs ([Benchmark](#benchmark)). Signing hashes no secret and needs no MPC, so it costs far less than key generation. |
| **Measured** | At bindings-v0.24.0-beta.1 ($N = 20$, $V = 80$): 3-of-4 1.42 MB sent per leaf per operator, 1.11 times bindings-v0.23.0 ($N = 18$, $V = 72$: 2-of-3 1.02 MB, 3-of-4 1.28 MB; 2-of-3 is not re-measured, about 1.13 MB by the ratio $80/72$). A $2^{18}$-leaf key took 38.5 min at 2-of-3 with three operators on one host at $N = 16$, $V = 64$, about 49 min at the new parameters by the same ratios. Signing inside charon's QBFT (measured at bindings-v0.23.0, 3-of-4, emulated per-message delay): ~124 ms at 17.5 ms one-way (35 ms RTT), ~173 ms at 35 ms one-way (70 ms RTT); tens of ms on a LAN. |

## Cluster security

Which shapes are supported, and how many corrupt or offline operators each tolerates, is in one table in pqdv:
[cluster shapes and security](https://github.com/ObolNetwork/pqdv/blob/main/docs/dv-architecture.md#cluster-shapes-and-security).
In short, the limits are:
- `t − 1`, the threshold;
- `m = floor((n-1)/2)`, the hash-only MPC's honest majority;
- the leaf: two messages at one leaf open a forgery. That bound depends on the agreement quorum `Q`, at `2Q − n − 1`,
  and on the signing quorums, at `2t − n − 1`.

This crate's built-in acknowledgement round is one such agreement layer. Its default quorum is `floor((n+t-1)/2) + 1`:
all `n` for 2-of-3 and 3-of-4, and 4 of 5 for 3-of-5. charon uses QBFT's quorum instead.

The round ends as soon as `Q` operators acknowledge the same leaf and message; the signers are then `t` of those
acknowledgers. A silent or refusing operator costs liveness only, so 3-of-5 keeps signing with one operator down, while
2-of-3 and 3-of-4 (`Q = n`) stop. `serve --ack-quorum` (or `ThresholdSigner::with_ack_quorum`) sets another `Q`. It must
satisfy `t ≤ Q ≤ n` and `2Q − n − 1 ≥ 1` (at 0, one corrupt operator could get two messages certified at one leaf), and the operator logs a warning when `2Q − n − 1 < t − 1`, since the cluster
then tolerates only `min(t − 1, m, 2Q − n − 1)`. `--ack-quorum 3` keeps a 3-of-4 cluster live with one operator down, but
drops the bound against a coalition that corrupts after the DKG erased its MPC keys from 2 to 1; `Q = 3` at 3-of-5
would tolerate none, so it is refused.

A trusted dealer would lift the MPC bound but not the equivocation bound.

**5-of-7's accepted gap.** 5-of-7 targets two faulty operators under a fixed membership and static corruption model.
During key generation the honest-holder condition holds for two faults but is not guaranteed at three: the three
holders of one signing term hold every copy of it, so if they collude they can plant values that no honest operator
checks, and leaves they plant may fail to sign or sign only with their help. A completed ceremony outside that bound may
leave some duties unable to sign reliably. Three-fault ceremony integrity, adaptive security and simultaneous
additional outages are outside the claim. The DKG accepts the shape as a named exception
([`doc/dkg.md` §4.7](doc/dkg.md)).

## Usage

Build the binary.

```sh
cargo build --release
```

Start each operator in its own terminal. `--threshold` sets $t$ of a new key; it defaults to $(n+1)/2$ for an odd count $n$ of operators and is required for an even $n$, such as `--threshold 3` with 4 operators. The `dkg` command also takes `--threshold`, which overrides the setting of each operator. An operator with `--admin` accepts admin commands after it connects to all peers. Each operator takes the rank of its address among all addresses as its number. The default quorum of a sign request is the operator that takes it and the next $t - 1$ operators that acknowledge the message.

```sh
target/release/tlxmss serve --addr 127.0.0.1:47360 --peers 127.0.0.1:47361 --peers 127.0.0.1:47362 --sk keys/p0 --admin 127.0.0.1:48360
target/release/tlxmss serve --addr 127.0.0.1:47361 --peers 127.0.0.1:47360 --peers 127.0.0.1:47362 --sk keys/p1
target/release/tlxmss serve --addr 127.0.0.1:47362 --peers 127.0.0.1:47360 --peers 127.0.0.1:47361 --sk keys/p2
```

For 3-of-4, start four operators with `--threshold 3`, for example:

```sh
target/release/tlxmss serve --addr 127.0.0.1:47360 --peers 127.0.0.1:47361 --peers 127.0.0.1:47362 --peers 127.0.0.1:47363 --sk keys/p0 --threshold 3 --admin 127.0.0.1:48360
```

Generate the key and its tree over the first `--leaves` keys, a power of two up to $2^{31}$, which prints the public key. A public surrogate node takes the place of each part of the tree of height $32$ with no keys. The operators hold the rows of all keys in memory during the ceremony, so the practical count is bounded by RAM. A key exists once; a second `dkg` fails.

```sh
target/release/tlxmss dkg --admin 127.0.0.1:48360 --leaves 1024
```

Or generate a key over several ranges of leaves with `--range FIRST-LAST`, repeated: sorted, disjoint, at most 16 ranges and $2^{31}$ leaves in all. The ceremony builds exactly these leaves, in the same batches; its cost is per leaf, wherever the leaves are. Ranges aligned on powers of two are tidiest, but any range works: an unaligned edge only adds a public surrogate hash per level. All operators must request the same ranges, or the ceremony aborts in its session round.

```sh
target/release/tlxmss dkg --admin 127.0.0.1:48360 --range 0-7 --range 16777316-16777323 --range 1073741824-1073741831
```

Sign a 40-byte message at a leaf of the key (an Ethereum signing root of 32 bytes and 8 zero bytes, as the `pq-orbit` specs sign it) (a leaf in a gap between the ranges, or past them, is refused), which prints the signature. Each operator records the one message that it acknowledges at a leaf, so a sign command with another message at a used leaf fails.

```sh
target/release/tlxmss sign --admin 127.0.0.1:48360 --leaf 0 --msg 030a11181f262d343b424950575e656c737a81888f969da4abb2b9c0c7ced5dc0000000000000000
```

Verify the signature with the unmodified verifier of leanVM.

```sh
target/release/tlxmss verify --pk <pk> --msg 030a11181f262d343b424950575e656c737a81888f969da4abb2b9c0c7ced5dc0000000000000000 --sig <sig>
```

A signing, with its acknowledgements, fails after `--sign-timeout` seconds ($60$ by default), for example when too many operators are silent. A signer needs $Q = \lfloor (n + t - 1)/2 \rfloor + 1$ acknowledgements of the same message, or `--ack-quorum`: $3$ at 2-of-3, $4$ at 3-of-5 and $4$ at 3-of-4. So up to $n - Q$ silent operators leave signing live, none at 2-of-3 and 3-of-4 by default. The default quorum of a sign request skips the operators that did not acknowledge; an explicit `--quorum` waits for its members.

### Keystore and public cache

Export the key share of an operator to a keystore and its public cache. The password comes from `TLXMSS_PASSWORD` or from `--password-file` (without its final newline). The command prints the public key, and the SHA-256 and size of the cache to stderr. `--layout gasper-v0` names the leaf layout the key was made for in the keystore's `layout`. The caches of all operators are the same file.

```sh
TLXMSS_PASSWORD=... target/release/tlxmss export --sk keys/p0 --chain-id 1 --out p0.keystore.json --cache cache.ssz
```

- The keystore is the one of the threshold keystore ERC (`ethereum/ERCs` `ERCS/erc-0000.md`, test vectors in [`vectors/erc/`](vectors/erc/README.md)), which has the shape of ERC-2335 and [ERC-8519](https://github.com/ethereum/ERCs/blob/master/ERCS/erc-8519.md): version `5`, scheme `leanxmss-threshold-prawns-v0`, a `crypto` section with scrypt ($N = 2^{18}$, `r = 8`, `p = 1`; or `--kdf pbkdf2` with $2^{18}$ rounds of HMAC-SHA-256), a 64-byte decryption key, AES-256-CTR and ERC-8519's SHA-256 checksum, extended to every clear field ([`doc/formats.md`](doc/formats.md#checksum)): changing a field a signer pins from needs the password.
- The secret is the ERC's SSZ `ThresholdShare`: `threshold`, `operators`, `index`, `public_parameter`, `term_seeds` in canonical term order, `pair_keys` (zero at `index`) and `vrf_seed` ($193 + 32$ B at 2-of-3, $257 + 32$ B at 3-of-4). It never holds the MPC keys of a 3-of-4 ceremony. The clear fields are `pubkey`, `chain_id` and `role` (ERC-8519's; role 0), `threshold`, `operators`, `index`, `leaves`, `layout` if known, `vrf` (`{root, slots: {first, last}}`) if the key has a VRF tree, `cache` (`{sha256, size, hash_tree_root}`) and `origin` for a dealer's key.
- A load runs the ERC's Loading checks in order ([`KeyShare::from_keystore`](src/signer.rs)): the version and scheme before the KDF; the share against the clear fields; the leaf ranges; the cache (size, SHA-256, header scheme, parameter set, ranges, `P` and root, rebuilt root); the VRF root over `vrf.slots`.
- `leaves` is the list of the ranges of the key, `[{"first": 0, "last": 7}, {"first": 16777316, "last": 16777323}]`.
- **The ceremony's staging directory.** The DKG writes the `operator` file, the VRF seed and (until its vote) the MPC keys unencrypted to the directory of the operator. A host that runs the ceremony through the C ABI names it explicitly (`staging_dir` of `tlxmss_dkg_new_ranges`) together with its `output_dir`, and the two must be apart (neither inside the other). Put the staging directory on tmpfs or under encryption, never on storage that is backed up or snapshotted, and wipe it with `tlxmss_dkg_cleanup_staging` after the export or on abandoning the ceremony: it overwrites, syncs and removes each file and reports every failure (`TLXMSS_ERASURE`). A failure to erase the MPC keys after the vote is reported too, not ignored. An overwrite cannot reach copies on a copy-on-write file system, a snapshot or a flash device, which is why the storage requirement comes first.
- The cache is an SSZ container `{header: Header, keys: List[Key, 2^31]}`. The header is `{scheme: ByteList[32], parameter_set: ByteList[32], ranges: List[Range, 16], public_parameter: Bytes20, root: Bytes20}` with `Range = {first: uint64, last: uint64}`, the scheme `leanxmss-threshold-prawns-v0` and the parameter set `leanXMSS:160-v1:h32w4T160` (the spec's signed context, then `h`, `w` and `T`; leanVM 0.24's caches named `leanXMSS:h32w4T160` and are refused): $8 + 105 + 16 r$ B with the offsets for $r$ ranges. A load refuses another scheme or parameter set. Then come the keys, range by range, each `{rows: Vector[Vector[Bytes20, 3], 80], commitment: Bytes20}` of $4{,}820$ B; the key of a leaf is at its row among the leaves of the ranges. [`src/cache.rs`](src/cache.rs) gives the byte layout. It leaves out the Merkle levels. A load rebuilds them from the chain ends, checks the root against `pubkey` and the size and SHA-256 against the keystore's `cache`, and then reads the rows of a key from the file when it signs.
- **Formats.** The keystore, the cache, the leaf records and the staging files have one format each, v0 ([`doc/formats.md`](doc/formats.md)). Nobody outside this repository ran the earlier formats, so they are not read any more; the formats will be versioned once a key runs on a public devnet. The keystore `version` stays $5$, the ERC-8519 version.

Start an operator from its keystore in place of `--sk`. The leaf records go to `--data-dir`, which must survive restarts: a fresh data dir forgets which roots the operator acknowledged. An operator from a keystore runs no DKG.

```sh
TLXMSS_PASSWORD=... target/release/tlxmss serve --addr 127.0.0.1:47360 --peers 127.0.0.1:47361 --peers 127.0.0.1:47362 --keystore p0.keystore.json --cache cache.ssz --data-dir data/p0 --admin 127.0.0.1:48360
```

### Signing protection (EIP-8559)

Move the leaf records of a key share in and out as [EIP-8559](https://github.com/ethereum/EIPs/pull/12926) files (`interchange_format_version` `"6"`), only while no signer holds the records. tlxmss knows no chain, so both take the chain's `genesis_validators_root`; an import refuses a file of another chain, of another version, or with no item of the keystore's key, before it touches the records.

```sh
TLXMSS_PASSWORD=... target/release/tlxmss signing-protection export --keystore p0.keystore.json --cache cache.ssz --data-dir records/p0 --genesis-validators-root 0x... --out p0.signing-protection.json
TLXMSS_PASSWORD=... target/release/tlxmss signing-protection import --keystore p0.keystore.json --cache cache.ssz --data-dir records/p0 --genesis-validators-root 0x... --file signing_protection-....json
```

- The export holds every partition: the leaves below each window, the used leaves of the windows and the last signed leaves; a partition that is pending or exhausted is used whole, so export after the fence. `signed_blocks` and `signed_attestations` are empty: the records hold no slots or epochs.
- The import is a union: every partition not exhausted becomes pending (recovery level 1). A duty partition gets its floor past the highest imported leaf in it, so the gaps below that leaf close too. The one-off region gets exactly the imported leaves marked used, so a file with leaves 0 and 2 (proof of possession and exit) leaves the deposit proof at leaf 1 open. The file has no per-leaf roots, so an imported leaf cannot be re-signed even with its own root. The import prints the counts of the file's blocks and attestations, which go to the validator client's slashing protection.
- `pubkey` is the group key, the same at every operator: keep one file per share. A union of several operators' files only over-refuses; another operator's file in place of this share's may miss leaves this share opened.
- These are the guard records of `steps::Signer` (the C ABI). `tlxmss serve` keeps acknowledgement files in its `--data-dir` instead: an import there does not close leaves for `serve`.
- A file that ethstaker-deposit-cli writes next to a solo keystore after the proof of possession (leaf 0) imports as is ([`vectors/eip-8559/`](vectors/eip-8559/README.md)).

### Library

A validator client signs through `tlxmss::signer::ThresholdSigner`, with no tokio types of its own. The signer runs on its own threads and also answers the sessions of its peers.

```rust
let key = KeyShare::from_keystore(&Keystore::read(path)?, &password, &cache)?;
// `network` is any transport: `net::connect` over TCP, `net::memory(n)` in process, or `Network::new` over frame sinks.
let signer = ThresholdSigner::new(key, &data_dir, network, Duration::from_secs(8))?;
assert!(key.covers(leaf)); // key.ranges() lists the leaves of the key; any other leaf is refused
let ticket = signer.submit(leaf, signing_root); // or submit_with_quorum(leaf, root, &quorum)
// Later, on the client's own loop:
match ticket.poll() {
    None => {} // not done yet
    Some(Ok(signature)) => {} // 2,264 bytes, checked with lean_xmss::verify
    Some(Err(SignError::Refused(_))) => {} // another root at this leaf, or a bad request
    Some(Err(SignError::Timeout | SignError::Failed(_))) => {} // retry, maybe with another quorum
}
```

A consensus-driven client drives the rounds itself with the stateless steps of [`src/steps.rs`](src/steps.rs) (C ABI: [`include/tlxmss.h`](include/tlxmss.h)). The two roles hold different data:

- **`steps::Signer`** (`tlxmss_signer_open_pinned`, or `tlxmss_signer_open` for ceremony tooling): the key share, opened from the keystore with its password, and the leaf records: a constant-size leaf guard per range (`src/guard.rs`; 64-leaf out-of-order window, re-sign of an identical root allowed). It makes the round-1 and round-2 parts.
  - The caller states how it opens the records (`steps::Mode`, `TLXMSS_OPEN_*`), with no default: **provision** once after the ceremony (fresh records, refused if any exist), **resume** on every restart (the record of every range must exist and belong to this share), **recover** when the records are lost or may be stale. Missing records never enable signing: a resume refuses them, and a recovery keeps every range disabled for both rounds, durably, until the caller raises its floor: for attestations the leaf of epoch $F = U + k + 1$, $U$ the epoch of the first trusted upper bound on the time at boot and $k$ the lookahead ($C + 3$ for the boot epoch $C$ at $k = 1$, where $U = C + 1$; the caller computes it), the accepted recovery cursor for a counter class. Any restore of the records from a backup goes through recover, since a byte-identical old record cannot be told from a current one.
  - Each record's header names the group public key, the operator index and the range, checked on every open, so the records of another validator or operator are refused even for an equal range. Round 2 writes and syncs the record before it releases a part; round 1 checks the same guard without I/O.
  - The signer owns the single-writer rule: an exclusive lock on `leafguard.lock` in the records directory, held while the signer lives.
  - Records move between signers as [EIP-8559](https://github.com/ethereum/EIPs/pull/12926) files (`Signer::export_8559` and `import_8559`, `tlxmss_signer_export_8559` and `tlxmss_signer_import_8559`, `tlxmss signing-protection`): the used leaf ranges of the group key, without per-leaf roots. An import is a union that never reopens a leaf, and leaves every partition at recovery level 1, pending its fence. Since no root is carried, it is conservative: an imported leaf is closed, and the identical signature at it cannot be served again ([`doc/formats.md`](doc/formats.md)).
  - The C handles are safe to free while other threads call them: the free waits for the calls in flight, and a later call fails with `TLXMSS_INVALID`. Passwords cross the ABI as byte buffers that the caller wipes.
  - **Without the cache** (`Signer::open_proved`, `tlxmss_signer_open_proved`): a signer that never holds the public cache, pinned to the cache's SSZ `hash_tree_root` in the lock. It takes each leaf's commitment with a proof against that root (`tlxmss_signer_add_proof`, 530 B for an eight-week key, 658 B for three years), only for leaves it asked for, and releases no round-2 part before it holds one (`TLXMSS_NO_COMMITMENT`). See `doc/formats.md`.
- **`steps::Combiner`** (`tlxmss_combiner_open_pinned`): pinned to the key's fields in the operator-signed cluster lock (public key, cache SHA-256 and root, t, n, leaves), and serves each leaf's commitment proof (`tlxmss_combiner_commitment_proof`) from a retained tree; public data only, from the public cache and the clear fields of a keystore (`pubkey`, `threshold`, `operators`, `leaves`, `cache`). It takes no password and never reads `crypto`, so a keystore with `crypto` removed works as well. It checks ρ against `c_e`, combines the parts of both rounds of any quorum and verifies the signature, with the same results as a signer's own combine. A DV client that sits between validator clients and their peers combines with it and holds no key material.

```rust
let combiner = Combiner::open(&public_json, &cache)?; // a keystore, or one without `crypto`
let rho = combiner.combine_round1(leaf, &quorum, &round1_parts)?; // checked against c_e
let signature = combiner.combine_round2(leaf, &root, &quorum, &rho, &round2_parts)?; // verified
```

### Leaf layouts of a distributed validator

[`src/layout.rs`](src/layout.rs) places the duties of a validator on leaves, deterministically. A layout is named and versioned: `gasper-v0` for the consensus-specs `pq` branch, `orbit-v0` for `pq-orbit` (the numbers may change in a later version). Each leaf signs once, so all operators must use the same layout, parameters and inputs.

| Leaves | `gasper-v0` | `orbit-v0` | Allocation |
|---|---|---|---|
| $0$ | the proof of possession (EIP-8483) | the same | fixed |
| $1$ | the deposit proof of possession (EIP-8394) | the same | fixed |
| $2$ | the voluntary exit | the same | fixed |
| $3$ onwards | spare one-offs to $2^8 - 1$ | spare one-offs to $2^4 - 1$ | re-bind only |
| $A = 2^{24}$ onwards | the attestation of epoch $e$ at $A + (e - e_0)$ | core: the same; orbit: none | by epoch |
| $2^{30}$, $2^{16}$ leaves | class 0, proposer: block and payload envelope | the same | planned |
| $2^{30} + 2^{16}$ | class 1, proposer preferences | the same | just in time |
| $2^{30} + 2 \cdot 2^{16}$ | class 2, PTC attestations | the same | planned |
| $2^{30} + 3 \cdot 2^{16}$ | class 3, aggregates | none: pq-orbit has no aggregation | planned |
| $2^{30} + 4 \cdot 2^{16}$ | none | class 4, orbit attestations | planned |

- `Layout::gasper_v0(anchor, lifetime)` and `Layout::orbit_v0(anchor, role, lifetime)` build them. The specs verify a signature at any leaf; the one-offs have fixed leaves (`OneOff`, `Layout::one_off_leaf`), a rule of the layout.
- **One-offs.** The proof of possession (leaf 0) and the exit (leaf 2) are canonical messages: a re-sign is idempotent and the leaf guard refuses another message. The deposit proof (leaf 1, [`src/deposit.rs`](src/deposit.rs)) is EIP-8394's proof of possession as ethereum/EIPs#12968 revises it: it binds the chain and the configuration (XMSS key, VRF root, execution address, max effective balance), serves a direct deposit and a preregistration alike, and is signed once: at leaf 1 for a key with none, again only for the identical configuration; a different configuration is refused once leaf 1 holds one. A re-bind at a spare leaf, 3 to 15, needs the explicit flag (`Signer::one_off_shares` with `OneOffRequest::Rebind`), is kept in the one-off record and warns that the earlier proof stays valid: while the key is unused, whoever holds it can deposit or preregister its configuration, so a re-bind only helps if that proof was never published. For a key whose keystore names a layout, the generic round 2, the C ABI and the networked signer refuse every spare leaf (`KeyShare::check_spare`); the flag is in the Rust API only for now. A tool also refuses a deposit proof when the EIP-8394 registry shows the key occupied or preregistered, or the chain a pending deposit or a validator for it. Sign one-offs from the same records every time; [`doc/formats.md`](doc/formats.md) has the one-off record.
- **orbit-v0 roles.** Every orbit-v0 key, `Role::Core` or `Role::Orbit`, has the epoch-indexed attestation window of gasper-v0, and a validator signs an epoch's leaf only when it is selected to attest, so promotions and demotions between the core and the orbit need nothing else. The counted attestation class `RareClass::Attestation` (class 4) stays available but is off by default (`with_classes` or `with_class_leaves` enables it). orbit-v0's counted classes follow the lifetime and the network the key is made for (`Profile`, `Layout::orbit_v0_plan`): the **mainnet profile** sizes proposer and preferences alike from the proposal rate of an 8,192 ETH validator on 35M ETH with a margin of 2 (`mainnet_counted_class_leaves`: 378 each for 8 weeks, 7,387 for 3 years); the **devnet profile** keeps the 8-week paces of 4,096 and 2,048 (`orbit_class_leaves`), as rare duties are far more frequent on small networks. Both have a **PTC window** of one leaf per epoch of the key (`Layout::ptc_leaf`, no counter) in its own region from $2^{31}$, for a key of any lifetime, as a validator holds at most one PTC seat per epoch whatever `PTC_SIZE` (64 at consensus-specs v1.7.5) and the core size. `orbit-v0-minimal` is the same layout without the PTC window, for smaller, faster key generation (the PTC earns no rewards).
- $e_0$, `anchor_epoch`, is the epoch of the fork that brings post-quantum keys. It is a parameter: no epoch is set yet, and every cluster of a network must pass the same one. An epoch before it has no leaf.
- `Layout::key_ranges(start, lifetime)` gives the ranges of a key: the one-offs, its attestation leaves, and the first `class_leaves` leaves of the region of each other class of the key, a power of two up to $2^{16}$. The default, `default_class_leaves(lifetime)`, scales with the lifetime: the next power of two of $\lceil L \cdot 2^{14} / 246{,}544 \rceil$, from $2^8$ to $2^{16}$, so $2^{14}$ for 3 years and 1,024 for the 8-week devnet lifetime. `layout.with_classes(class_leaves, classes)` sets the classes of the key, each at `class_leaves`, and omits the others, whose duties are then refused; `layout.with_class_leaves(class, leaves)` sizes one class. The caller derives `start` from the cluster definition, for example its hashed timestamp, so that keys do not all expire at once. `MAINNET_LIFETIME_EPOCHS` (246,544, about 3 years) and `DEVNET_LIFETIME_EPOCHS` (12,600, about 8 weeks) are the usual lifetimes.
- **Rare duties** take the next leaf of their class from a counter: `base + counter`. The counter only grows; a leaf taken by a duty that then failed is skipped, never reused. The operators must agree on the counters.
  - A **planned** class has duties that the beacon state assigns ahead (proposer lookahead, PTC seats, aggregator selection, the orbit). `Layout::plan(counters, duties)` gives the leaves of the set of duties of a planning period, sorted by slot and kind, so the same set gives the same leaves.
  - A **just-in-time** class (proposer preferences) has duties not assigned ahead. `Layout::allocate(counters, duties)` gives their leaves in the signing order that charon's QBFT fixes.
  - `plan` refuses a just-in-time duty and `allocate` refuses a planned one. A class that runs out refuses its duty, and the key must be rotated first.
  - The leaf guard keeps a window of 64 leaves per range, so planned duties of a class, orbit attestations among them, may complete out of order within 64 duties; the recovery fence of a counter class is its accepted counter.
- **Sizing.** For $N$ validators and $L$ epochs, a validator expects about $2 \cdot 32 L / N$ proposer leaves and about $32 L / N$ preferences, $512 \cdot 32 L / N$ PTC leaves and $32768\, L / N$ aggregates (16 aggregators per committee). For 3 years at $N = 10^6$ that is about 16, 8, 4,040 and 8,080 leaves: $2^{14}$ per class covers twice the largest, down to about 500,000 validators (250,000 for PTC). The counts are linear in $L$, hence the scaled default. Fewer validators after consolidation, or a small devnet, mean more rare duties each, so choose `class_leaves` for the expected count.
- **Cost.** A 3-year gasper-v0 key (246,544 epochs) with all four classes has $256 + 246{,}544 + 4 \times 16{,}384 = 312{,}336$ leaves, about $2^{18.25}$: 1.27 times an attestation-only key. An 8-week key has $256 + 12{,}600 + 4 \times 1{,}024 = 16{,}952$ at its default class size (78,392 at $2^{14}$ per class): about 24.1 GB sent per operator at 3-of-4 (1.42 MB per leaf), against about 112 GB. An 8-week orbit-v0 key has $16 + 12{,}600 + 378 + 378 + 12{,}600 = 25{,}972$ leaves under the mainnet profile (about 37.1 GB) and $16 + 12{,}600 + 4{,}096 + 2{,}048 + 12{,}600 = 31{,}360$ under the devnet one (about 44.8 GB, a 151 MB cache); a 3-year mainnet key 507,878 leaves with its PTC window and 261,334 without.
- Aggregator selection must come from the VRF, not a leaf. Sync-committee messages need a class of their own if the fork keeps that committee.

## Benchmark

### DKG of the single tree

At leanVM bindings-v0.24.0-beta.1 ($N = 20$, $V = 80$), `bench/run.py --t 3 --n 4 --leaves 256 --concurrency 4` on the host below (collector mode, batches of 128 chains, run at `nice -n 19`), against the same run at bindings-v0.23.0 ($N = 18$, $V = 72$) and at $N = 16$, $V = 64$:

| Group | Rounds per batch (chains / commitments) | Sent per leaf per operator (min / mean / max) | At $N = 18$, $V = 72$ | Ratio | Signatures |
| --- | --- | ---: | ---: | ---: | --- |
| 3-of-4 | $199$ / $101$ | $1{,}420{,}637$ / $1{,}423{,}845$ / $1{,}427{,}053$ B | $1{,}280{,}614$ B | $1.112$ | 4 of 4 pass `verify` |
| 2-of-3 (bindings-v0.23.0) | $198$ / $100$ | $1{,}015{,}593$ B | $883{,}199$ B at $N = 16$ | $1.15$ | 4 of 4 pass `verify` |

A chain step hashes `P || ADRSc || y` (62 bytes, one block). `P || ADRSc` is 42 bytes, so `y` starts two bytes into lane 5 and still spans three lanes (5 to 7): each part of a sharing shifts its value into them, a linear step, and a hash takes $36{,}992$ AND gates with two secret inputs, as at $N = 18$. A key has 80 chains (72 before) and 9 output lanes a chain; the rounds do not change. The model of [`doc/dkg.md`](doc/dkg.md) 4.6 gives $1{,}419{,}008$ B at 3-of-4, $0.34\%$ below the measured mean; the rest is mostly the multiplication check, whose field is now leanVM's `F192` (upstream dropped `F128`), 1.5 times the check's bytes. A key of $2^{18}$ leaves sends about $373$ GB per operator at 3-of-4 and about $296$ GB at 2-of-3.

The table below is of the earlier parameters ($N = 16$, $V = 64$, leanVM 2af6d8f).

A run of `dkg --leaves 1024` with all operators on one host (12 vCPUs, 31 GiB, shared by all operators), in the default collector mode with batches of $128$ chains. A key of $2^{10}$ leaves has $65{,}536$ chains of length $4$. The wall time is that of the `dkg` command, which includes the seed generation. The bytes and the peak RSS are of the tree ceremony, as the serve logs print them.

| Group  | Wall time | Rounds per batch (chains / commitments) | Sent per operator | Peak RSS per operator |
| ------ | --------: | --------------------------------------- | ----------------: | --------------------: |
| 2-of-3 |   $7.8$ s | $198$ / $100$                           |         $904$ MB  |      $668$–$684$ MB   |
| 3-of-5 |  $30.2$ s | $198$ / $100$                           |  $1.097$–$1.099$ GB |   $1.44$–$1.58$ GB  |
| 3-of-4 |  $24.9$ s | $199$ / $101$                           |  $1.136$–$1.139$ GB |   $0.82$–$0.91$ GB  |

**4-of-6 and 4-of-7 beside 3-of-4** (2026-12-30, bindings-v0.26.0, one `bench/run.py --t 3 4 4 --n 4 6 7 --leaves 512
--concurrency 8` run with every operator on one host of 12 threads shared with other jobs, at `nice -n 10`):

| Group | Sent per leaf per operator (mean / max) | Ratio to 3-of-4 | Wall time, 512 leaves | Rounds (chains / commitments) | Peak RSS per operator |
| --- | ---: | ---: | ---: | --- | ---: |
| 3-of-4 | $1{,}423{,}845$ / $1{,}427{,}053$ B | $1$ | $27.3$ s | $199$ / $101$ | $0.44$–$0.49$ GB |
| 4-of-6 | $1{,}559{,}746$ / $1{,}569{,}377$ B | $1.095$ | $58.9$ s | $199$ / $101$ | $1.07$–$1.31$ GB |
| 4-of-7 | $1{,}547{,}366$ / $1{,}550{,}315$ B | $1.087$ | $121.3$ s | $198$ / $100$ | $1.81$–$2.26$ GB |

Traffic per operator grows by under 10%. The wall times grow mostly because six or seven operators share the host's
CPUs; with one machine per operator the time is set by upload, so it grows by about the same 10%. Every quorum of
each shape signs, and the signatures pass `verify`, in the tests `after_a_dkg_at_4_of_6_every_one_of_the_15_quorums_signs`
and `after_a_dkg_at_4_of_7_every_one_of_the_35_quorums_signs` (DKG) and
`every_quorum_of_a_dealt_key_at_4_of_6_and_4_of_7_gives_one_signature` (dealer).

The signatures of the 2-of-3 and 3-of-5 runs, at leaves $0$, $1$ and $1023$, pass `verify`, and another message fails it. The 3-of-4 row is a later run of `bench/run.py --t 3 --n 4` on the same host with a fuzz job beside it: $1{,}110{,}804$ B per leaf per operator on average ($1.26\times$ 2-of-3; the model of the design note gives $1{,}108{,}206$ B), and at $4{,}096$ leaves $89.4$ s and $0.90$–$1.04$ GB. Its signatures at 4 leaves pass `verify`.

### DKG of the two layers (upstream numbers)

The following tables are the numbers of upstream for the two-layer leanXMSS, with a top tree of $2^{16}$ leaves, bottom trees of $2^{16}$ more, and WOTS keys of $58$ chains of length $4$. No run of this fork measured them.

The following table gives the traffic that each operator sends for one bottom tree. The average rate is over the $2^{16}$ epochs of $384$ s.

| Group  | Mode      | Rounds per batch | Sent per operator | Average rate |
| ------ | --------- | ---------------- | ----------------- | ------------ |
| 2-of-3 | peer      | $126$            | $52.5$ GB         | $2.09$ KB/s  |
| 3-of-5 | collector | $198$            | $63.7$ GB         | $2.53$ KB/s  |
| 4-of-7 | collector | $198$            | $70.7$ GB         | $2.81$ KB/s  |
| 5-of-9 | collector | $198$            | $81.4$ GB         | $3.24$ KB/s  |

The following table gives the wall time of one bottom tree and its bottleneck (C for computation, L for latency, B for bandwidth). Each operator runs on one c4-highmem-8 machine with $8$ vCPUs and $32$ GiB.

| Profile  |      RTT |     Upload |        2-of-3 |        3-of-5 |        4-of-7 | 5-of-9 (estimate) |
| -------- | -------: | ---------: | ------------: | ------------: | ------------: | ----------------: |
| P1       |   $1$ ms |   no limit | $2.5$ min / C | $6.0$ min / C |  $22$ min / C |     $129$ min / C |
| P140     | $140$ ms |   $1$ Gbps | $8.9$ min / B |  $13$ min / B |  $31$ min / L |     $226$ min / C |
| P235     | $235$ ms |   $1$ Gbps |  $10$ min / B |  $15$ min / L |  $45$ min / L |     $284$ min / L |
| P140-100 | $140$ ms | $100$ Mbps |  $75$ min / B |  $92$ min / B | $104$ min / B |     $242$ min / C |

- The RTT of $140$ ms is the average latency of a cluster in the [report of Lido and Obol](https://obol.org/lido_obol_2.pdf).
- The RTT of $235$ ms is the recommended latency inside a cluster in the [Simple DVT test of Lido](https://blog.obol.org/lido-simple-dvt-wave-1-testing-complete).
- More RAM with more batches in flight hides the latency.
- More cores make the compute faster.
- The bandwidth stays the floor. With the bandwidth as the bottleneck, the DKG time is about the traffic divided by the upload rate.
- The column for 5-of-9 is an estimate from the measured groups, with no run. It is the worst case, the compute time plus the max of bandwidth and latency time.

### Sign

A quorum of $t$ operators signs in $2$ rounds with no MPC, as [`doc/sign.md`](doc/sign.md) specifies. Before the two rounds, all operators agree on the leaf and the message. The note assumes this agreement by consensus. The proof of concept does it with one exchange of acknowledgements, which is step 0.

0. Each operator acknowledges the leaf and the message and sends its acknowledgement to all $n$ operators. A signer continues as soon as $Q = \lfloor (n + t - 1)/2 \rfloor + 1$ operators (or `--ack-quorum`) acknowledge the same leaf and message. A refusing operator sends an empty acknowledgement, and a silent one sends nothing, so the round tolerates $n - Q$ of them together.
1. Each signer sends its part of $F(A_{\mathrm{rnd}}(e))$ to the other signers. Then each signer grinds the randomizer and finds the codeword.
2. Each signer sends its part of $F(x_p)$ for each chain with a codeword digit below $3$. Then each signer unmasks the chain values.

A part has $20$ B. Let $k$ be the number of chains with a digit below $3$. The $80$ digits sum to $160$, so $27 \le k \le 80$, and $k \approx 46.4$ on average over the codewords.

| Round          | Bytes from one signer to each other signer     | At $k = 46$ | At $k = 80$ |
| -------------- | ---------------------------------------------- | ----------- | ----------- |
| Agreement      | $44$, also to the operators outside the quorum | $44$ B      | $44$ B      |
| 1              | $20$                                           | $20$ B      | $20$ B      |
| 2              | $20 k$                                         | $920$ B     | $1{,}600$ B |
| Rounds 1 and 2 | $20 (k + 1)$                                   | $940$ B     | $1{,}620$ B |

The signature has $2{,}264$ B: the leaf index (4 B, big-endian since leanVM 0.26), the randomizer, $80$ chain values and $32$ path nodes, of $20$ B each but the leaf index. In the local runs above (bindings-v0.23.0), a `sign` command took $27$–$98$ ms; the bench above signs in about 71 ms (median, 3-of-4, one host). The signing steps alone, at bindings-v0.26.0 (`cargo test --release --lib signing_step_timings -- --ignored --nocapture`, 3-of-4, 64 attestation leaves, an AMD Ryzen 5 3600 shared with other jobs, 2026-12-29): a round-1 share takes about 2 µs; a signer's round-2 shares for one quorum, with its durable leaf record, about 18 ms at the median and 46 ms at p95 (the randomizer search has a long tail); combining from public data about 9 ms at the median and 37 ms at p95; verifying 28 µs.

## Credits and licence

- **Origin.** tlxmss is a fork of [han0110/threshold-lean-xmss](https://github.com/han0110/threshold-lean-xmss) by Han:
  the DKG, the GS20 check, PRAWNS signing, and the Lean proofs in [`formal/`](formal). Those proofs model his
  two-layer protocol, not this fork's single tree, 3-of-4 conversion or consensus-driven signing.
- **This fork, by Obol** ([pqdv](https://github.com/ObolNetwork/pqdv) has the analysis):
  - single-tree leanXMSS;
  - non-`2t − 1` shapes;
  - the VRF seed, keystore, SSZ cache, signer API and C ABI;
  - the EIP-8483 demo.
- **Based on:**
  - the [PRAWNS](https://eprint.iacr.org/2026/2142) threshold PRF;
  - [CDI05](https://doi.org/10.1007/978-3-540-30576-7_19) replicated secret sharing;
  - the [Goyal–Song](https://eprint.iacr.org/2020/134) batch check;
  - the [leanXMSS](https://github.com/leanEthereum/leanVM) scheme and its verifier.

Licensed under either of [Apache License 2.0](LICENSE-APACHE) or [MIT](LICENSE-MIT), at your option, as upstream.

