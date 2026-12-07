# Threshold leanXMSS

> [!WARNING]
> This is an experimental proof of concept. It has no security audit and no complete security proof. Please do not use it.

This repository implements threshold t-of-n leanXMSS (EIP-8450), for n = 2t-1 and for 3-of-4 (the DKG refuses 5-of-7 and 5-of-6, see below), base on the [leanXMSS note](https://github.com/TomWambsgans/sphincs.art/blob/9a528527d2d0ea41d2b3b322d2548c0828569a6d/leanXMSS.tex).

- Key generation is an honest-majority MPC over the replicated secret sharing of [Cramer, Damgard and Ishai](https://doi.org/10.1007/978-3-540-30576-7_19).
- The batch check of [Goyal and Song](https://eprint.iacr.org/2020/134) is the defense of the MPC against malicious operators, with abort.
- Signing uses the threshold PRF of [PRAWNS](https://eprint.iacr.org/2026/2142) and needs no MPC.

See [`doc/dkg.md`](doc/dkg.md) for the DKG and [`doc/sign.md`](doc/sign.md) for signing.

> [!NOTE]
> This fork (branch `obol/single-layer`) targets the single-tree leanXMSS of leanVM [`2af6d8f`](https://github.com/leanEthereum/leanVM/commit/2af6d8f490ec198bed25d87948c89bd896b87832) (leanVM #1019): one XMSS tree of height 32 over WOTS+C keys of $64$ chains, a $32$ B public key `root || P` and a $1{,}556$ B signature. One ceremony generates the key and a tree over its first $2^k$ keys, with a public surrogate node (a hash of `P` alone) for each subtree with no keys. The unmodified `lean_xmss::verify` of leanVM checks the signatures.
>
> `doc/dkg.md`, `doc/sign.md`, the slides and the Lean proofs in [`formal/`](formal) still describe the two-layer protocol of upstream (top tree, bottom trees, top keys that sign bottom roots). The proofs do not cover the single tree, its vote (kind byte 3, over the rows, the commitments and the root) or the removal of the bottom-tree locks.

## Cluster

The table compares threshold BLS with threshold leanXMSS for some $t$-of-$n$ clusters. Each cell is the number of faulty operators that the cluster tolerates.

Both schemes run QBFT before each signature, and an honest operator signs only the message that QBFT decides. QBFT tolerates $f = \lfloor (n-1)/3 \rfloor$ Byzantine operators with the quorum $q = \lfloor (n+f)/2 \rfloor + 1$. Each cluster of the table has $t \le q$.

- Unforgeability is against a static coalition of corrupt operators.
- Safety is against Byzantine operators. No two messages get a signature for one slot.
- Liveness is against offline operators. The other operators continue to sign.

| Cluster | Unforgeability <br> (BLS) | Unforgeability <br> (leanXMSS + dealer) | Unforgeability <br> (leanXMSS + DKG) | Safety | Liveness |
| ------- | ------------------------- | --------------------------------------- | ------------------------------------ | ------ | -------- |
| 2-of-3  | $1$                       | $1$                                     | $1$                                  | $0$    | $1$      |
| 3-of-4  | $2$                       | $2$                                     | $\textcolor{red}{1}$                 | $1$    | $1$      |
| 3-of-5  | $2$                       | $2$                                     | $2$                                  | $1$    | $1$      |
| 4-of-7  | $3$                       | $3$                                     | $3$                                  | $2$    | $2$      |
| 5-of-7  | $4$                       | $4$                                     | $\textcolor{red}{3}$                 | $2$    | $2$      |
| 5-of-9  | $4$                       | $4$                                     | $4$                                  | $2$    | $3$      |

The DKG of leanXMSS is an MPC with only symmetric primitives. Such an MPC keeps its secrets against fewer than $n/2$ corrupt operators. It computes the one-time keys of each tree, so its limit is also the limit of the unforgeability.

- For $n = 2t - 1$ (2-of-3, 3-of-5, 4-of-7, 5-of-9) one replicated sharing serves both signing and the MPC.
- For 3-of-4 the MPC runs on a second sharing with terms of $m = \lfloor (n-1)/2 \rfloor = 1$ operator, and the DKG converts the PRF values of the signing sharing into it with one more round per batch. Its unforgeability is $m = 1$ against a coalition during the DKG; the operators erase the MPC keys after the vote. See [`doc/dkg.md`, Section 4](doc/dkg.md#4-shapes-other-than-n--2t---1).
- The DKG refuses 5-of-7 and 5-of-6: a coalition of $m$ there holds a whole signing term and could input its PRF values unchecked.

A trusted dealer computes the trees in the clear, so the limit of the MPC does not apply.

| Property                           | Faulty operators that the cluster tolerates |
| ---------------------------------- | ------------------------------------------- |
| Unforgeability (BLS)               | $t - 1$                                     |
| Unforgeability (leanXMSS + dealer) | $t - 1$                                     |
| Unforgeability (leanXMSS + DKG)    | $\min(t - 1, \lfloor (n-1)/2 \rfloor)$      |
| Safety                             | $f$                                         |
| Liveness                           | $n - q$                                     |

## Usage

Build the binary.

```sh
cargo build --release
```

Start each operator in its own terminal. `--threshold` sets $t$ of a new key; it defaults to $(n+1)/2$ for an odd count $n$ of operators and is required for an even $n$, such as `--threshold 3` with 4 operators. The `dkg` command also takes `--threshold`, which overrides the setting of each operator. An operator with `--admin` accepts admin commands after it connects to all peers. Each operator takes the rank of its address among all addresses as its number. The default quorum of a sign request is the operator that takes it and the next $t - 1$ operators.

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

Sign a 32-byte message at a leaf below the count of keys, which prints the signature. Each operator records the one message that it acknowledges at a leaf, so a sign command with another message at a used leaf fails.

```sh
target/release/tlxmss sign --admin 127.0.0.1:48360 --leaf 0 --msg 030a11181f262d343b424950575e656c737a81888f969da4abb2b9c0c7ced5dc
```

Verify the signature with the unmodified verifier of leanVM.

```sh
target/release/tlxmss verify --pk <pk> --msg 030a11181f262d343b424950575e656c737a81888f969da4abb2b9c0c7ced5dc --sig <sig>
```

A signing, with its acknowledgements, fails after `--sign-timeout` seconds ($60$ by default), for example when an operator is silent. The acknowledgements need all $n$ operators, so one silent operator stops every signing until it is back. A signer needs $Q = \lfloor (n + f)/2 \rfloor + 1$ acknowledgements of the same message with $f = \lfloor n/2 \rfloor$: $3$ at 2-of-3, $4$ at 3-of-5 and $4$ at 3-of-4.

### Keystore and public cache

Export the key share of an operator to a keystore and its public cache. The password comes from `TLXMSS_PASSWORD` or from `--password-file` (without its final newline). The command prints the public key, and the SHA-256 of the cache to stderr. The caches of all operators are the same file.

```sh
TLXMSS_PASSWORD=... target/release/tlxmss export --sk keys/p0 --out p0.keystore.json --cache cache.ssz
```

- The keystore has the shape of ERC-2335 and [ERC-8519](https://github.com/ethereum/ERCs/blob/master/ERCS/erc-8519.md): version `5`, scheme `tlxmss`, a `crypto` section with scrypt ($N = 2^{18}$, `r = 8`, `p = 1`; or `--kdf pbkdf2` with $2^{18}$ rounds of HMAC-SHA-256), a 64-byte decryption key, AES-256-CTR and the SHA-256 checksum.
- The secret is the `operator` file of the DKG and then the VRF seed ($178 + 32$ B at 2-of-3, $243 + 32$ B at 3-of-4). It never holds the MPC keys of a 3-of-4 ceremony. The clear fields are `pubkey`, `threshold`, `operators`, `index`, `vrf_root` and `vrf_slots` if the key has a VRF tree, `leaves` and `cache_checksum`.
- The cache is an SSZ container: a header `{leaves: uint64, public_parameter: Bytes16, root: Bytes16}` of $40$ B, then for each key `{rows: Vector[Vector[Bytes16, 3], 64], commitment: Bytes16}` of $3{,}088$ B. It leaves out the Merkle levels. A load rebuilds them from the chain ends, checks the root against `pubkey` and the SHA-256 against `cache_checksum`, and then reads the rows of a key from the file when it signs.

Start an operator from its keystore in place of `--sk`. The leaf records go to `--data-dir`, which must survive restarts: a fresh data dir forgets which roots the operator acknowledged. An operator from a keystore runs no DKG.

```sh
TLXMSS_PASSWORD=... target/release/tlxmss serve --addr 127.0.0.1:47360 --peers 127.0.0.1:47361 --peers 127.0.0.1:47362 --keystore p0.keystore.json --cache cache.ssz --data-dir data/p0 --admin 127.0.0.1:48360
```

### Library

A validator client signs through `tlxmss::signer::ThresholdSigner`, with no tokio types of its own. The signer runs on its own threads and also answers the sessions of its peers.

```rust
let key = KeyShare::from_keystore(&Keystore::read(path)?, &password, &cache)?;
// `network` is any transport: `net::connect` over TCP, `net::memory(n)` in process, or `Network::new` over frame sinks.
let signer = ThresholdSigner::new(key, &data_dir, network, Duration::from_secs(8))?;
let ticket = signer.submit(leaf, signing_root); // or submit_with_quorum(leaf, root, &quorum)
// Later, on the client's own loop:
match ticket.poll() {
    None => {} // not done yet
    Some(Ok(signature)) => {} // 1,556 bytes, checked with lean_xmss::verify
    Some(Err(SignError::Refused(_))) => {} // another root at this leaf, or a bad request
    Some(Err(SignError::Timeout | SignError::Failed(_))) => {} // retry, maybe with another quorum
}
```

## Benchmark

### DKG of the single tree

A run of `dkg --leaves 1024` with all operators on one host (12 vCPUs, 31 GiB, shared by all operators), in the default collector mode with batches of $128$ chains. A key of $2^{10}$ leaves has $65{,}536$ chains of length $4$. The wall time is that of the `dkg` command, which includes the seed generation. The bytes and the peak RSS are of the tree ceremony, as the serve logs print them.

| Group  | Wall time | Rounds per batch (chains / commitments) | Sent per operator | Peak RSS per operator |
| ------ | --------: | --------------------------------------- | ----------------: | --------------------: |
| 2-of-3 |   $7.8$ s | $198$ / $100$                           |         $904$ MB  |      $668$–$684$ MB   |
| 3-of-5 |  $30.2$ s | $198$ / $100$                           |  $1.097$–$1.099$ GB |   $1.44$–$1.58$ GB  |
| 3-of-4 |  $24.9$ s | $199$ / $101$                           |  $1.136$–$1.139$ GB |   $0.82$–$0.91$ GB  |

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

0. Each operator acknowledges the leaf and the message and sends its acknowledgement to all $n$ operators. A signer continues only when $Q = \lfloor (n + t - 1)/2 \rfloor + 1$ operators acknowledge the same leaf and message. A refusing operator sends an empty acknowledgement, so the round tolerates $n - Q$ refusals. One silent operator stops it.
1. Each signer sends its part of $F(A_{\mathrm{rnd}}(e))$ to the other signers. Then each signer grinds the randomizer and finds the codeword.
2. Each signer sends its part of $F(x_p)$ for each chain with a codeword digit below $3$. Then each signer unmasks the chain values.

A part has $16$ B. Let $k$ be the number of chains with a digit below $3$. The $64$ digits sum to $133$, so $20 \le k \le 59$, and $k \approx 35.2$ on average over the codewords.

| Round          | Bytes from one signer to each other signer     | At $k = 35$ | At $k = 59$ |
| -------------- | ---------------------------------------------- | ----------- | ----------- |
| Agreement      | $36$, also to the operators outside the quorum | $36$ B      | $36$ B      |
| 1              | $16$                                           | $16$ B      | $16$ B      |
| 2              | $16 k$                                         | $560$ B     | $944$ B     |
| Rounds 1 and 2 | $16 (k + 1)$                                   | $576$ B     | $960$ B     |

The signature has $1{,}556$ B: the leaf index, the randomizer, $64$ chain values and $32$ path nodes. In the local runs above, a `sign` command took $27$–$98$ ms.
