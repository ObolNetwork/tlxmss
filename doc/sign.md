# Signing

> [!WARNING]
> This is an experimental proof of concept. It has no security audit and no complete security proof. Please do not use it.

> [!NOTE]
> This document describes the two-layer leanXMSS of upstream. The code of this fork follows the single-tree leanXMSS of leanVM bindings-v0.26.0 (5693a0f, the lean-xmss spec format: public key `P ‖ root`, big-endian leaf index, context `leanXMSS:160-v1`): one tree of height 32 over WOTS keys of 80 chains of 20-byte values, FIPS 205 compressed addresses in `Th`, a 40-byte public key and message and a 2,264-byte signature, one ceremony over the keys of a few ranges of leaves, such as its first $2^k$ keys, with public surrogates ([`dkg.md`](dkg.md) Section 3.1, Fewer keys), no top keys and no bottom-tree locks, and a tree vote over the rows, the commitments and the root. See the README.

This note gives the signing protocol. It needs no MPC. It uses the threshold PRF of [BBDLN26](https://eprint.iacr.org/2026/2142) and the outputs of the key generation in [`dkg.md`](dkg.md).

## 1. Legend

### 1.1 Symbols

| symbol                                                                                 | meaning                                                                      |
| -------------------------------------------------------------------------------------- | ---------------------------------------------------------------------------- |
| $J$                                                                                    | the quorum, a set of $t$ operators that sign together                        |
| $m$                                                                                    | the message, 32 bytes                                                        |
| $e$                                                                                    | the index of the one-time key that signs, used for one message only          |
| $P$                                                                                    | the public parameter                                                         |
| $\mathrm{Th}(P, A, M)$                                                                 | the tweakable hash of [Wam26](#references) at address $A$ on input $M$       |
| $x_{l,p} = A_{\mathrm{prf}}(e, l, p)$                                                  | the PRF input of position $p$ on chain $l$, for $l < 58$ and $p < 4$         |
| $A_{\mathrm{rnd}}(e, s)$, $A_{\mathrm{msg}}(e)$                                        | the addresses of the randomizer, at step $s$, and of the message digest      |
| $A_{\mathrm{rnd}}(e) = A_{\mathrm{rnd}}(e, 0)$                                         | the input of the randomizer value                                            |
| $\mathrm{H16}$                                                                         | the first 16 bytes of the Keccak-256 hash $H$                                |
| $`F(x) = \bigoplus_T \mathrm{H16}(\texttt{"tlxmss-prf"} \,\Vert\, \mathrm{seed}_T \,\Vert\, x)`$ | the threshold PRF                                                            |
| $`\mathrm{cpk}_e`$, $c_e$                                                              | the public outputs of the key generation for key $e$, see [`dkg.md`](dkg.md) |
| $`f_{l,p}(y) = \mathrm{Th}(P, A_{\mathrm{chain}}(e, p), y \,\Vert\, l)`$               | the chain step from position $p$ to $p + 1$ on chain $l$                     |

### 1.2 Inputs

Every signer knows the public inputs.

- These are $P$, $`\mathrm{cpk}_e`$ and $c_e$.
- They also include the stored top layer signature and the Merkle path of key $e$.

Signer $P_i$ holds two kinds of secret keys, as in the key generation.

- It holds $`\mathrm{seed}_T`$ for each term $T$ with $i \notin T$.
- It holds $K_{ij} = K_{ji}$ for each other operator $j$.

## 2. Building blocks

### 2.1 Eval

#### Syntax

$`\mathsf{Eval}_i(x, m, J) \to y_i`$. Local. It is $\mathsf{Eval}'$ of [BBDLN26](https://eprint.iacr.org/2026/2142), Section 5.1.

#### Protocol

Each term goes to its first holder in $J$.
```math
L_i = \{\, T \in \mathcal T : \min (J \setminus T) = i \,\}
```

The part of $P_i$ adds its terms and one mask for each co-signer.
```math
y_i = \bigoplus_{T \in L_i} \mathrm{H16}(\texttt{"tlxmss-prf"} \,\Vert\, \mathrm{seed}_T \,\Vert\, x) \ \oplus \bigoplus_{j \in J \setminus \{i\}} \mathrm{H16}(\texttt{"tlxmss-mask"} \,\Vert\, K_{ij} \,\Vert\, x \,\Vert\, m \,\Vert\, J)
```

Each $\texttt{"name"}$ is a tag block of 32 bytes, as [`dkg.md`, 1.1.4](dkg.md#114-keys-and-pseudorandom-streams) defines. The two tags are a difference from the note, which defines the PRF and the masks with no tag.

#### Correctness

- The sets $L_i$ for $i \in J$ partition $\mathcal T$, because $\lvert J \rvert = t > t - 1 = \lvert T \rvert$.
- $P_i$ holds every term of $L_i$, because $i \in J \setminus T$.

#### Security

With the masks, $\mathsf{Eval}$ and $\mathsf{Combine}$ form a context-aware threshold PRF with the evaluation context $m$ [BBDLN26, Sec. 5.1](https://eprint.iacr.org/2026/2142).

| part          | [BBDLN26](https://eprint.iacr.org/2026/2142)                        | here                                                                      |
| ------------- | ------------------------------------------------------------------- | ------------------------------------------------------------------------- |
| term function | a secure PRF                                                        | a hash with the tag $\texttt{"tlxmss-prf"}$                              |
| masks         | two for each pair, under $k_{ij}$ and $k_{ji}$                      | one for each pair, under $K_{ij}$, with the tag $\texttt{"tlxmss-mask"}$ |
| proof         | adaptive security in the random-oracle model, Def. 2.2 and Thm. 5.1 | the Lean proof of the signing claim, with one context for each point      |

- The combination of shares of $F(x)$ for two different messages leaves a sum of masks of the two contexts.
- The result is $F(x)$ only if that sum is zero.

<details>
<summary>Example 2-of-3</summary>

For $`J = \{0, 1\}`$, the terms are $`\{0\}`$, $`\{1\}`$ and $`\{2\}`$. Let $`M = \mathrm{H16}(\texttt{"tlxmss-mask"} \,\Vert\, K_{01} \,\Vert\, x \,\Vert\, m \,\Vert\, J)`$.

| signer | $L_i$                | $y_i$                                                                                                                               |
| ------ | -------------------- | ----------------------------------------------------------------------------------------------------------------------------------- |
| $P_0$  | $`\{1\}`$, $`\{2\}`$ | $`\mathrm{H16}(\texttt{"tlxmss-prf"} \Vert \mathrm{seed}_1 \Vert x) \oplus \mathrm{H16}(\texttt{"tlxmss-prf"} \Vert \mathrm{seed}_2 \Vert x) \oplus M`$ |
| $P_1$  | $`\{0\}`$            | $`\mathrm{H16}(\texttt{"tlxmss-prf"} \Vert \mathrm{seed}_0 \Vert x) \oplus M`$                                                                |

</details>

<details>
<summary>Example 3-of-5</summary>

For $`J = \{0, 1, 2\}`$, the 10 terms split as follows.

| signer | $L_i$                                                    | count |
| ------ | -------------------------------------------------------- | ----- |
| $P_0$  | $`\{1,2\}, \{1,3\}, \{1,4\}, \{2,3\}, \{2,4\}, \{3,4\}`$ | 6     |
| $P_1$  | $`\{0,2\}, \{0,3\}, \{0,4\}`$                            | 3     |
| $P_2$  | $`\{0,1\}`$                                              | 1     |

Each $y_i$ also carries two masks, one for each co-signer.

</details>

### 2.2 Combine

#### Syntax

$`\mathsf{Combine}(\{y_i\}_{i \in J}) \to F(x)`$. Local. It is $\mathsf{Combine}'$ of [BBDLN26](https://eprint.iacr.org/2026/2142), Section 5.1.

#### Protocol

```math
F(x) = \bigoplus_{i \in J} y_i
```

#### Correctness

- Each term appears in exactly one $L_i$, so the terms give $F(x)$.
- Each mask appears twice, in $y_i$ and in $y_j$, because $K_{ij} = K_{ji}$. So the masks cancel.

<details>
<summary>Example 2-of-3</summary>

With the parts above, $`y_0 \oplus y_1 = \mathrm{H16}(\texttt{"tlxmss-prf"} \Vert \mathrm{seed}_0 \Vert x) \oplus \mathrm{H16}(\texttt{"tlxmss-prf"} \Vert \mathrm{seed}_1 \Vert x) \oplus \mathrm{H16}(\texttt{"tlxmss-prf"} \Vert \mathrm{seed}_2 \Vert x) = F(x)`$, because $M \oplus M = 0$.

</details>

## 3. Protocol

The quorum $J$ signs $m$ at key $e$ in 2 rounds, after all operators agree on $(e, m)$ as in 3.1. Each signer runs the same steps, and each signer aborts alone.

### 3.1 The agreement on the message

The honest operators must agree on one message for each key before a signer sends a part, as 4.1 explains. The note [Wam26, Section 2.3] assumes this agreement by consensus.

- A deployment needs an agreement layer above the signing, for example the consensus layer that gives the message.
- The proof of concept has an exchange of acknowledgements in its place (`src/node/serve.rs`). An operator acknowledges one $(e, m)$ for each key, and a signer starts round 1 only with acknowledgements of $(e, m)$ from more than $(n + t - 1)/2$ operators.

The exchange ends as soon as $Q$ operators acknowledge $(e, m)$, and $J$ is then $t$ of them, so up to $n - Q$ silent or refusing operators cost no liveness. $Q = \lfloor (n + t - 1)/2 \rfloor + 1$ by default; an operator can set another $Q$ with $t \le Q \le n$ and $2Q - n - 1 \ge 1$ (at $0$, one corrupt operator acknowledging two messages lets two sets of honest operators certify both). Two sets of $Q$ acknowledgers share $2Q - n$ operators, so two messages at one key need $2Q - n$ corrupt operators, and the cluster tolerates $\min(t - 1, m, 2Q - n - 1)$; the operator logs a warning when $2Q - n - 1 < t - 1$.

### 3.2 Round 1, the randomizer value

1. $P_i$ computes $`y_i = \mathsf{Eval}_i(A_{\mathrm{rnd}}(e), m, J)`$ and sends it to each other signer.
2. $P_i$ computes $`\rho_e = \mathsf{Combine}(\{y_j\}_{j \in J})`$, which is $F(A_{\mathrm{rnd}}(e))$.
3. $P_i$ aborts unless $\rho_e$ matches the commitment.
```math
\mathrm{Th}\big( P,\ A_{\mathrm{com}}(e),\ \rho_e \big) = c_e
```
$A_{\mathrm{com}}(e)$ is the compressed address of type 17 (`wots::ADRS_COMMITMENT`) at key $e$, a type no leanXMSS or
leanSPHINCS hash uses; the input has the shape of a chain step.

### 3.3 Grinding, with no message

4. $P_i$ computes the start of the search.
```math
R_0 = \mathrm{Trunc}_{20}\big( H( P \,\Vert\, A_{\mathrm{grind}}(e) \,\Vert\, \rho_e \,\Vert\, m ) \big)
```
$A_{\mathrm{grind}}(e)$ is the compressed address of type 18 (`wots::ADRS_GRIND_BASE`), which no leanVM hash uses, and
the input has 102 bytes: its address type separates it from every `Th` input of leanXMSS (62, 82 or 1,642 bytes), and
its length from upstream's `first_randomizer` (116 bytes, which hashes `SK.prf`) and the message digest (124 bytes).

5. $P_i$ takes the first $R$ of $R_0, R_0 + 1, R_0 + 2, \dots$ (big endian, mod $2^{160}$) whose digest is a codeword,
   with the digest of leanXMSS at the pinned bindings-v0.26.0 (as since v0.24.0-beta.1), which also hashes the root and
   the leaf index:
```math
d = H\big( R \,\Vert\, P \,\Vert\, \mathrm{root} \,\Vert\, \mathrm{FRAME} \,\Vert\, m \,\Vert\, \mathrm{BE}_{32}(e) \big)
```
6. The codeword gives the position $p_l < 4$ of each chain $l < 58$. The positions sum to 106. (In this fork's single
   tree, $l < 80$ and the positions sum to 160.)

All signers find the same $R$, because the search is a function of $\rho_e$ and $m$.

### 3.4 Round 2, the chain values

7. For each chain $l$ with $p_l < 3$, $P_i$ computes $`y_{i,l} = \mathsf{Eval}_i(x_{l,p_l}, m, J)`$. It sends all $y_{i,l}$ to each other signer.
8. $P_i$ computes $`F(x_{l,p_l}) = \mathsf{Combine}(\{y_{j,l}\}_{j \in J})`$ and the chain value $\sigma_l$.
```math
\sigma_l = \begin{cases} F(x_{l,0}) & \text{if } p_l = 0, \\ \mathrm{cpk}_e[l, p_l] \oplus F(x_{l,p_l}) & \text{if } p_l \in \{1, 2\}, \\ \mathrm{cpk}_e[l, 3] & \text{if } p_l = 3. \end{cases}
```
9. $P_i$ aborts unless each chain value leads to the chain end.
```math
f_{l,2} \circ \dots \circ f_{l,p_l}(\sigma_l) = \mathrm{cpk}_e[l, 3] \quad \text{for each } l
```

### 3.5 Output

10. The bottom layer signature is $(R, \sigma_0, \dots, \sigma_{57})$ with the Merkle path of key $e$.
11. The signature is $e$, the bottom layer signature and the stored top layer signature. It is a plain leanXMSS signature of 2,404 bytes.

### 3.6 Cost

Let $k$ be the number of chains with $p_l < 3$. Then $23 \le k \le 58$, and $k \approx 37$ on average.

| round     | each signer sends to each other signer      | bits    |
| --------- | ------------------------------------------- | ------- |
| agreement | $(e, m)$, also to the operators outside $J$ | $288$   |
| 1         | $y_i$ at $A_{\mathrm{rnd}}(e)$              | $128$   |
| 2         | $y_{i,l}$ for $k$ chains                    | $128 k$ |

### 3.7 The top layer

The key generation signs the root $r_b$ of bottom tree $b$ with top key $b$ by steps 1 to 10 at the top layer, after the vote of the tree in [`dkg.md`](dkg.md).

- $m = r_b$ has 16 bytes, and the masks take $r_b$ with 16 zero bytes.
- $J$ is the first $t$ operators. Each other operator receives the parts of $J$ and combines them. So each operator stores the same signature, or it aborts when a member of $J$ sends it a wrong part.
- A failed codeword search in step 5 comes after the parts of round 1 went out. The Lean oracle `topRequestAnswer` gives no part of round 1 for such a tree. In the random-oracle model with a new search for each try, one search fails with probability at most $(1 - \mathrm{CODE\_SIZE} / 2^{128})^{2^{32}}$, half the bound of `signingCorrectness` in [`formal/README.md`](../formal/README.md).
- No agreement comes first, because each honest operator signs only the root of the first kept tree $b$.
- The note, Section 2.1, signs the root in MPC with no masks on the top keys.

## 4. Security

The signing targets the unforgeability of a threshold one-time signature, the game of [BBDLN26, Def. 3.2, Fig. 3](https://eprint.iacr.org/2026/2142). Lean proves the formal claim of 4.2 for the signing with a trusted dealer. The four theorems of [`formal/ThresholdLeanXmssDkg/README.md`](../formal/ThresholdLeanXmssDkg/README.md) cover the key generation of the Lean model, as [`dkg.md`, 3.3](dkg.md#33-security) gives. They do not certify the Rust code.

The reduction of [BBDLN26, Thm. 3.1](https://eprint.iacr.org/2026/2142) uses two properties.

- The threshold PRF is secure [BBDLN26, Def. 2.2, Thm. 5.1](https://eprint.iacr.org/2026/2142). The formal claim has the terms of a call on a hidden key in its place.
- The one-time signature is secure. Here it is leanXMSS [Wam26](#references), in place of the Winternitz scheme of [BBDLN26, Sec. 3.1](https://eprint.iacr.org/2026/2142).

The game differs from [BBDLN26, Fig. 3](https://eprint.iacr.org/2026/2142) in three points.

- $\mathsf{Eval}$ and the signing oracle take the quorum $J$, as [BBDLN26, Sec. 4](https://eprint.iacr.org/2026/2142) allows.
- Line 8 requires $t > (n + \lvert D \rvert)/2$, which fails for $n = 2t - 1$, $\lvert D \rvert = t - 1$ and $t \ge 2$. In its place, the honest operators agree on one message for each key, as in 4.1.
  - In general line 8 holds iff $\lvert D \rvert \le 2t - n - 1$: two quorums of $t$ then share an honest operator, whose record of the key stops a second message.
  - At 3-of-4 that is $\lvert D \rvert \le 1$, which is the bound $m = 1$ of the key generation ([`dkg.md`, 4.5](dkg.md#45-signing-at-3-of-4)). So 3-of-4 needs no agreement for its unforgeability bound, and the record of each honest operator is enough. At 5-of-7 line 8 holds only up to 2, below its $m = 3$ (design note, Section 2.8).
- $c_e$ from the key generation fixes the randomizer value $F(A_{\mathrm{rnd}}(e))$, in place of the commit-reveal of [BBDLN26, Sec. 3.4](https://eprint.iacr.org/2026/2142). So the same $m$ at key $e$ gives the same signature again.

The corruption is adaptive [BBDLN26, Def. 3.2](https://eprint.iacr.org/2026/2142), for at most $t - 1$ operators over the lifetime of the key.

- The adversary gets the public key and the top tree at the start. A successful tree request gives a bottom tree with the opened randomizer value of its top key.
- A corruption gives only the keys of an operator. So an operator must erase the private state of the seed generation and of each ceremony.
- The erasure does not make the key generation of [`dkg.md`](dkg.md) secure against adaptive corruption.

### 4.1 Authorization

- Each honest operator signs at most one message at a key, but two quorums can have different honest operators. With $`D = \{0\}`$ in a 2-of-3 committee, the quorums $`\{0, 1\}`$ and $`\{0, 2\}`$ can sign two messages at one key.
- So the honest operators agree on $(e, m)$ before any of them sends a part, as in 3.1. The formal game has this agreement as the field `bound` of `Tsig.SignerState`.
- The exchange of the proof of concept stops at $n - Q + 1$ silent operators, and at one when $Q = n$.
- The record of an honest operator stops a second message only while it survives. A lost record, or one restored from a backup, would let the operator sign again at a used key, so the signer never opens missing records as a fresh start: it resumes only records of its own share (public key, operator index, range), and a recovered signer refuses both rounds at a range until the caller installs a fence above any key it may have used (`src/guard.rs`).

### 4.2 The formal claim

The formal claim `ThresholdLeanXmssStronglyUnforgeable` is in the random-permutation model of EthLib. Each hash is Keccak-256 over one random permutation of the Keccak state, and the adversary queries the permutation and its inverse.

| part    | content                                                                                                                                                                  |
| ------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| budgets | $q$ own permutation calls, forward and inverse, and $r \le 2^{64}$ requests to the operators, refusals and repeats included                                              |
| bound   | $(q + 2^{10} + r + \lceil N/4 \rceil + 2) / 2^{127}$, for $n \le 32$ and $N = \binom{n}{t-1} + n^2$                                                                      |
| win     | a forgery that verifies and is fresh                                                                                                                                     |
| fresh   | fewer than $t$ operators, corrupt or with a released part, can give chain parts for its message at its key, or it differs from the canonical honest signature at its key |

Both budgets hold on every path of the forger program and for every answer. [`formal/ThresholdLeanXmss/README.md`](../formal/ThresholdLeanXmss/README.md) gives the scope and the limits of the claim.

## References

| key                                                                                                             | reference                                                                                                                                                                                    |
| --------------------------------------------------------------------------------------------------------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| [BBDLN26](https://eprint.iacr.org/2026/2142)                                                                    | D. Boneh, B. Bünz, J. D., Y. Litchev, K. Nazirkhanova. PRAWNS: Threshold Hash-Based Signatures from Threshold PRFs. [ePrint 2026/2142](https://eprint.iacr.org/2026/2142)                    |
| [Wam26](https://github.com/TomWambsgans/sphincs.art/blob/9a528527d2d0ea41d2b3b322d2548c0828569a6d/leanXMSS.tex) | T. Wambsgans. leanXMSS candidate. [github.com/TomWambsgans/sphincs.art/leanXMSS.tex](https://github.com/TomWambsgans/sphincs.art/blob/9a528527d2d0ea41d2b3b322d2548c0828569a6d/leanXMSS.tex) |
