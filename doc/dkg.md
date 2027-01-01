# DKG

> [!WARNING]
> This is an experimental proof of concept. It has no security audit and no complete security proof. Please do not use it.

> [!NOTE]
> This document describes the two-layer leanXMSS of upstream. The code of this fork follows the single-tree leanXMSS of leanVM bindings-v0.26.0 (5693a0f, the lean-xmss spec format: public key `P ‖ root`, big-endian leaf index, context `leanXMSS:160-v1`): one tree of height 32 over WOTS keys of 80 chains of 20-byte values, FIPS 205 compressed addresses in `Th`, a 40-byte public key and message and a 2,264-byte signature, one ceremony over the keys of a few ranges of leaves, such as its first $2^k$ keys, with public surrogates (Section 3.1, Fewer keys), no top keys and no bottom-tree locks, and a tree vote over the rows, the commitments and the root. See the README.

This note gives the MPC building blocks that the protocol uses, and a toy example for understanding.

> [!NOTE]
> Sections 1 to 3 assume $n = 2t - 1$, where one replicated sharing serves both signing and the MPC. Section 4 gives the
> other shapes the code supports, such as 3-of-4: the MPC then runs on a second sharing with terms of size
> $m = \lfloor (n-1)/2 \rfloor$, and a conversion moves the PRF values into it. Read $t - 1$ as $m$ and $t$ as
> $n - m$ in Sections 1 and 2 for the MPC sharing.

## 1. Building blocks

### 1.1 Legend

#### 1.1.1 Parties and field

| symbol                                                        | meaning                                                                                                      |
| ------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------ |
| $n = 2t - 1$                                                  | operators $P_0, \dots, P_{n-1}$                                                                              |
| $t - 1$                                                       | corrupt operators at most, malicious, security with unanimous abort [GL05](https://eprint.iacr.org/2002/040) |
| $\mathbb F_2$                                                 | the field of the circuit                                                                                     |
| $\mathbb F_{192}$                                             | the field of the check, the leanVM field $\mathbb F_{64}[y]/(y^3 + y + 1)$ (`F192`; `F128` before leanVM 0.24) |
| $\mathbb F$                                                   | either of the two, in a building block that works over both. Both have characteristic 2, so $+$ is XOR and $- = +$   |
| $\mathrm{GF}(2^8) = \mathbb F_2[x]/(x^8 + x^4 + x^3 + x + 1)$ | the field of the examples, elements written as integers ($x = 2$, $2^{-1} = 141$, $3^{-1} = 246$)            |
| $\alpha_i = i + 1$                                            | the evaluation point of $P_i$                                                                                |
| $H$                                                           | a collision-resistant hash                                                                                   |
| $\mathrm{H16}$                                                | the first 16 bytes of $H$                                                                                    |

#### 1.1.2 Terms and sharings

| symbol                                                                       | definition                                                                                                                 |
| ---------------------------------------------------------------------------- | -------------------------------------------------------------------------------------------------------------------------- |
| $`\mathcal T = \{T \subseteq \{0, \dots, n-1\} : \lvert T \rvert = t - 1\}`$ | the terms                                                                                                                  |
| $`\mathrm{holders}(T) = \{i : i \notin T\}`$                                 | the $t$ operators holding $T$                                                                                              |
| $[\negthinspace[ v ]\negthinspace]$                                          | the replicated sharing $v = c + \sum_{T \in \mathcal T} v_T$, with public part $c$ and $v_T$ held by $\mathrm{holders}(T)$ |
| $\langle v \rangle$                                                          | the Shamir sharing, in which $P_i$ holds $v_i = V(\alpha_i)$, with $\deg V \le t - 1$ and $V(0) = v$                       |
| $`\{v\}`$                                                                    | the additive sharing, in which $P_i$ holds $v_i$ and $v = \sum_i v_i$                                                      |
| $[\negthinspace[ A ]\negthinspace]$                                          | a vector, shared elementwise                                                                                               |

- A coalition of $t - 1$ operators lacks exactly one term, the term equal to itself.
- The three sharings have these uses.
  - $[\negthinspace[ \cdot ]\negthinspace]$ is the sharing of every wire.
  - $\langle \cdot \rangle$ needs $n$ distinct points, so it exists over $\mathbb F_{192}$ only and is used in the check only.
  - $`\{\cdot\}`$ is the output of a multiplication and is reshared in the next round.
- For 2-of-3, a term is one operator, written $k$ for $`\{k\}`$, held by the two operators other than $P_k$.

#### 1.1.3 Public constants of a group $(n, t)$

| constant                                                           | definition                                                                                                                                                                        |
| ------------------------------------------------------------------ | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| $`\mathrm{pairs}_i \subseteq \mathcal T \times \mathcal T`$        | a balanced partition of all pairs of terms, pair $(A, B)$ given to an operator holding both ($\lvert A \cup B \rvert \le 2t - 2 < n$)                                             |
| $T_i$                                                              | the term lacking $i + 1, \dots, i + t - 1 \pmod n$, filled by $P_i$ in a reshare                                                                                                  |
| $`\mathcal C = \{T_0, \dots, T_{n-1}\}`$                           | the filled terms                                                                                                                                                                  |
| $\mathrm{owner}(T) \in \mathrm{holders}(T)$                        | a balanced choice of one holder per term                                                                                                                                          |
| $\psi_T(X) = \prod_{j \in T} \frac{X + \alpha_j}{\alpha_j}$        | the polynomial of term $T$ ($f_A$ in [CDI05](https://doi.org/10.1007/978-3-540-30576-7_19)), with $\deg \psi_T = t - 1$, $\psi_T(0) = 1$ and $\psi_T(\alpha_j) = 0$ for $j \in T$ |
| $\lambda_i = \prod_{j \ne i} \frac{\alpha_j}{\alpha_j + \alpha_i}$ | the Lagrange weight of $\alpha_i$ at $0$ among all $n$ points                                                                                                                     |

<details>
<summary>Example 2-of-3</summary>

For 2-of-3, the constants are $\alpha = (1, 2, 3)$, $\lambda = (1, 1, 1)$, $(T_0, T_1, T_2) = (1, 2, 0)$ and $\mathrm{owner}(0, 1, 2) = (P_1, P_2, P_0)$.

The constants of each term $k$ follow.

| term $k$ | holders    | $\mathrm{owner}(k)$ | $\psi_k(X)$ | $\psi_k(\alpha_0)$ | $\psi_k(\alpha_1)$ | $\psi_k(\alpha_2)$ |
| -------- | ---------- | ------------------- | ----------- | ------------------ | ------------------ | ------------------ |
| 0        | $P_1, P_2$ | $P_1$               | $1 + X$     | not held           | 3                  | 2                  |
| 1        | $P_0, P_2$ | $P_2$               | $1 + 141X$  | 140                | not held           | 141                |
| 2        | $P_0, P_1$ | $P_0$               | $1 + 246X$  | 247                | 246                | not held           |

The constants of each operator $P_i$ follow.

| operator | held terms | $T_i$ | $`\mathrm{pairs}_i`$        |
| -------- | ---------- | ----- | --------------------------- |
| $P_0$    | 1, 2       | 1     | $`\{(1,2), (2,1), (2,2)\}`$ |
| $P_1$    | 0, 2       | 2     | $`\{(0,0), (0,2), (2,0)\}`$ |
| $P_2$    | 0, 1       | 0     | $`\{(0,1), (1,0), (1,1)\}`$ |

</details>

<details>
<summary>Example 3-of-5</summary>

A term of 3-of-5 is a set of two operators, for example {0,1}. A subscript writes it as 01, for example $v_{01}$. The tables and the tuples list the 10 terms in the order of the first table.

For 3-of-5, the constants are $\alpha = (1, 2, 3, 4, 5)$ and $\lambda = (1, 208, 208, 209, 209)$. The filled terms $T_0, \dots, T_4$ are {1,2}, {2,3}, {3,4}, {0,4} and {0,1}.

The constants of each term $T$ follow.

| term $T$ | holders         | $\mathrm{owner}(T)$ | $\psi_T(X)$         | $\psi_T(\alpha_0)$ | $\psi_T(\alpha_1)$ | $\psi_T(\alpha_2)$ | $\psi_T(\alpha_3)$ | $\psi_T(\alpha_4)$ |
| -------- | --------------- | ------------------- | ------------------- | ------------------ | ------------------ | ------------------ | ------------------ | ------------------ |
| {0,1}    | $P_2, P_3, P_4$ | $P_2$               | $1 + 140X + 141X^2$ | not held           | not held           | 1                  | 15                 | 14                 |
| {0,2}    | $P_1, P_3, P_4$ | $P_1$               | $1 + 247X + 246X^2$ | not held           | 1                  | not held           | 9                  | 8                  |
| {1,2}    | $P_0, P_3, P_4$ | $P_4$               | $1 + 123X + 123X^2$ | 1                  | not held           | not held           | 7                  | 7                  |
| {0,3}    | $P_1, P_2, P_4$ | $P_4$               | $1 + 202X + 203X^2$ | not held           | 143                | 142                | not held           | 1                  |
| {1,3}    | $P_0, P_2, P_4$ | $P_0$               | $1 + 70X + 232X^2$  | 175                | not held           | 174                | not held           | 174                |
| {2,3}    | $P_0, P_1, P_4$ | $P_1$               | $1 + 61X + 176X^2$  | 140                | 141                | not held           | not held           | 141                |
| {0,4}    | $P_1, P_2, P_3$ | $P_3$               | $1 + 83X + 82X^2$   | not held           | 244                | 245                | 1                  | not held           |
| {1,4}    | $P_0, P_2, P_3$ | $P_2$               | $1 + 223X + 41X^2$  | 247                | not held           | 246                | 246                | not held           |
| {2,4}    | $P_0, P_1, P_3$ | $P_3$               | $1 + 164X + 199X^2$ | 98                 | 99                 | not held           | 99                 | not held           |
| {3,4}    | $P_0, P_1, P_2$ | $P_0$               | $1 + 153X + 153X^2$ | 1                  | 122                | 122                | not held           | not held           |

The constants of each operator $P_i$ follow.

| operator | held terms                               | $T_i$ | $`\mathrm{pairs}_i`$ |
| -------- | ---------------------------------------- | ----- | -------------------- |
| $P_0$    | {1,2}, {1,3}, {2,3}, {1,4}, {2,4}, {3,4} | {1,2} | 20 pairs             |
| $P_1$    | {0,2}, {0,3}, {2,3}, {0,4}, {2,4}, {3,4} | {2,3} | 20 pairs             |
| $P_2$    | {0,1}, {0,3}, {1,3}, {0,4}, {1,4}, {3,4} | {3,4} | 20 pairs             |
| $P_3$    | {0,1}, {0,2}, {1,2}, {0,4}, {1,4}, {2,4} | {0,4} | 20 pairs             |
| $P_4$    | {0,1}, {0,2}, {1,2}, {0,3}, {1,3}, {2,3} | {0,1} | 20 pairs             |

Each cell gives the operator $i$ with $`(A, B) \in \mathrm{pairs}_i`$, for row $A$ and column $B$.

| $(A, B)$ | {0,1} | {0,2} | {1,2} | {0,3} | {1,3} | {2,3} | {0,4} | {1,4} | {2,4} | {3,4} |
| -------- | ----- | ----- | ----- | ----- | ----- | ----- | ----- | ----- | ----- | ----- |
| {0,1}    | 4     | 4     | 4     | 4     | 4     | 4     | 3     | 2     | 3     | 2     |
| {0,2}    | 4     | 4     | 4     | 4     | 4     | 4     | 3     | 3     | 1     | 1     |
| {1,2}    | 3     | 4     | 3     | 4     | 4     | 0     | 3     | 0     | 0     | 0     |
| {0,3}    | 2     | 1     | 4     | 2     | 2     | 1     | 2     | 2     | 1     | 1     |
| {1,3}    | 4     | 4     | 0     | 2     | 0     | 0     | 2     | 0     | 0     | 0     |
| {2,3}    | 4     | 1     | 4     | 1     | 0     | 1     | 1     | 0     | 1     | 1     |
| {0,4}    | 3     | 3     | 3     | 2     | 2     | 1     | 3     | 3     | 3     | 2     |
| {1,4}    | 3     | 3     | 0     | 2     | 2     | 0     | 3     | 2     | 3     | 0     |
| {2,4}    | 3     | 1     | 0     | 1     | 0     | 1     | 3     | 3     | 1     | 0     |
| {3,4}    | 2     | 1     | 0     | 2     | 2     | 1     | 2     | 2     | 0     | 1     |

</details>

#### 1.1.4 Keys and pseudorandom streams

| symbol                                           | definition                                        |
| ------------------------------------------------ | ------------------------------------------------- |
| $`\mathrm{seed}_T`$                              | a key known to $\mathrm{holders}(T)$              |
| $K_{ij} = K_{ji}$                                | a key known to $P_i$ and $P_j$                    |
| $`\mathrm{prss}_T = \mathrm{seed}_T`$            | the PRSS key of $T$                               |
| $`\mathrm{prss}_{ij} = K_{ij}`$                  | the PRSS key of $P_i$ and $P_j$                   |
| $\mathsf{PRG}(\mathrm{key}, \rho, \mathrm{idx})$ | a pseudorandom stream for round $\rho$, used once |

The PRSS keys are the keys of the seed generation, one key for each term as in [CDI05](https://doi.org/10.1007/978-3-540-30576-7_19). The tag $\texttt{"rss-prss"}$ keeps the streams apart from the PRF and the signing masks.

The PRG key of a stream is $`\mathrm{H16}(\texttt{"rss-prss"} \,\Vert\, \mathrm{key} \,\Vert\, \mathrm{sid})`$, with the session id $\mathrm{sid}$ of the ceremony from 3.1. The round label $\rho$ holds the channel number and the round, and the AES input holds $\rho$, the index and the block counter. A session id has a fresh value of each honest operator, so no stream input repeats over the life of the keys.

The index $\mathrm{idx}$ is $0$ for reshare masks, and $1$ for coins and final masks.

Each use of $H$ except $\mathrm{Th}$ hashes a tag block of 32 bytes first. The tag block is the ASCII name of the use, padded on the right with `_` to 32 bytes. In a hash input, $\texttt{"name"}$ is this tag block.

- A $\mathrm{Th}$ input is $P \,\Vert\, A \,\Vert\, M$, and bytes 24 to 31 of it are the zero bytes of the address $A$.
- A tag block has no zero byte, so no $\mathrm{Th}$ input starts with a tag block. A tag of 24 bytes or fewer can be equal to the start of a $\mathrm{Th}$ input, because $P$ is random and the first 8 bytes of $A$ vary.
- All tag blocks are different. So two domains of $H$ in the protocol never hash the same input. The formal model gives each use its own domain, a constructor of `Query`.
- The seed generation hashes the phase byte $0$ first after each of its three tags.

The tags of the threshold PRF and of the signing masks are a difference from the note, which defines both with no tag.

| tag                                                              | input after the tag                                                 | section                          |
| ---------------------------------------------------------------- | ------------------------------------------------------------------- | -------------------------------- |
| $\texttt{"tlxmss-copy"}$                                        | the copy $v_T$                                                      | 1.7                              |
| $\texttt{"rss-prss"}$                                            | a PRSS key and the session id, which give a PRG key                 | 1.1.4                            |
| $\texttt{"tlxmss-derive"}$                                      | the phase, the kind and the parts, which the next three rows give   | 3.1                              |
| kind $0$                                                         | all parts of $P$, and the first 16 bytes of the hash give $P$       | 3.1                              |
| kind $1$                                                         | the parts of $\mathrm{holders}(T)$ in increasing order              | 3.1                              |
| kind $2$                                                         | the part of the lower of $i, j$ for the higher, then the other part | 3.1                              |
| $\texttt{"tlxmss-shared-keys"}$                                 | the phase and the term keys that the sender and the receiver share  | 3.1                              |
| $\texttt{"tlxmss-commit"}$                                      | the phase, the sender, the receiver and the reveal                  | 3.1                              |
| $\texttt{"tlxmss-prf"}$                                         | $`\mathrm{seed}_T`$ and the PRF input $x$                           | 3.1                              |
| $\texttt{"tlxmss-vote"}$                                        | the kind of the ceremony and its public result                      | 3.1                              |
| $\texttt{"tlxmss-session"}$                                     | the descriptor and the fresh values of all operators in their order | 3.1                              |
| $\texttt{"tlxmss-mask"}$                                        | $K_{ij}$, $x$, $m$ and $J$                                          | [`sign.md`](sign.md#21-eval) 2.1 |

#### 1.1.5 Building-block table

| building block            | input $\to$ output                                                                  | rounds                  | messages                                                       | section |
| ------------------------- | ----------------------------------------------------------------------------------- | ----------------------- | -------------------------------------------------------------- | ------- |
| $\mathsf{Rand}$           | $\to [\negthinspace[ r ]\negthinspace]$                                             | 0                       | none                                                           | 1.2     |
| $\mathsf{MulRep}$         | $`[\negthinspace[ x ]\negthinspace], [\negthinspace[ y ]\negthinspace] \to \{xy\}`$ | 0                       | none                                                           | 1.3     |
| $\mathsf{MulSh}$          | $`\langle x \rangle, \langle y \rangle \to \{xy\}`$                                 | 0                       | none                                                           | 1.4     |
| $\mathsf{Conv}$           | $[\negthinspace[ v ]\negthinspace] \to \langle v \rangle$                           | 0                       | none                                                           | 1.5     |
| $\mathsf{Reshare}$        | $`\{v\} \to [\negthinspace[ v ]\negthinspace]`$                                     | 1 (2 in collector mode) | $n(t-1)$                                                       | 1.6     |
| $\mathsf{Rerand}$         | $[\negthinspace[ v ]\negthinspace] \to [\negthinspace[ v ]\negthinspace]$           | 1                       | $n(t-1)$                                                       | 1.6     |
| $\mathsf{OpenRep}$        | $[\negthinspace[ v ]\negthinspace] \to v$                                           | 1                       | $n\binom{n-1}{t-2}$ copies and $n(t-1)\binom{n-1}{t-2}$ hashes | 1.7     |
| $\mathsf{OpenSh}$         | $\langle v \rangle \to v$                                                           | 1                       | $n(n-1)$                                                       | 1.8     |
| $\mathsf{Coin}$ (derived) | $\to r$ public                                                                      | 1                       | as $\mathsf{OpenSh}$                                           | 1.9     |

The building blocks compose by one rule. A product is $`\{\cdot\}`$, and $`\{\cdot\}`$ is reshared to $[\negthinspace[ \cdot ]\negthinspace]$ in the next round.

#### 1.1.6 Notation against the literature

[GS20](https://eprint.iacr.org/2020/134) counts $t$ corrupt among $n = 2t + 1$. Here $t$ is the quorum size, so a sharing $`[x]_t`$ of [GS20](https://eprint.iacr.org/2020/134) has degree $t - 1$ here.

| here                                                                              | literature                                                                                                                                                        |
| --------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| $\langle x \rangle$, degree $t - 1$                                               | $`[x]_t`$ in [GS20](https://eprint.iacr.org/2020/134)                                                                                                             |
| $[\negthinspace[ x ]\negthinspace]$                                               | replicated sharing of [CDI05](https://doi.org/10.1007/978-3-540-30576-7_19), [AFL+16](https://eprint.iacr.org/2016/768), [MR18](https://eprint.iacr.org/2018/403) |
| $\psi_T$                                                                          | $f_A$ in [CDI05](https://doi.org/10.1007/978-3-540-30576-7_19), $A = [n] \setminus T$ for a maximal unqualified set $T$                                           |
| $\lambda_i$                                                                       | Lagrange coefficients at $0$ from all $n$ shares                                                                                                                  |
| $(\langle A \rangle, \langle B \rangle, \langle C \rangle)$, $C = \sum_e A_e B_e$ | the inner-product tuple $`([\boldsymbol x]_t, [\boldsymbol y]_t, [z]_t)`$ of [GS20, §4](https://eprint.iacr.org/2020/134)                                         |
| halving, $r$                                                                      | compression of [GS20](https://eprint.iacr.org/2020/134) with $k = 2$, challenge $r$                                                                               |
| $\mathsf{Coin}$                                                                   | $\mathcal F_{\mathrm{coin}}$ of [GS20](https://eprint.iacr.org/2020/134)                                                                                          |

### 1.2 Rand

#### Syntax

$\mathsf{Rand}(\rho, \mathrm{idx}) \to [\negthinspace[ r ]\negthinspace]$. Local.

#### Protocol

Each holder of $T$ sets
```math
r_T = \mathsf{PRG}(\mathrm{prss}_T, \rho, \mathrm{idx}).
```

#### Correctness

The holders of $T$ share $`\mathrm{prss}_T`$.

#### Privacy

A coalition lacks one PRSS key, so one term of $r$ is pseudorandom to it.

<details>
<summary>Example 2-of-3</summary>

| term | computed by | $r_T$ |
| ---- | ----------- | ----- |
| 0    | $P_1, P_2$  | 4     |
| 1    | $P_0, P_2$  | 5     |
| 2    | $P_0, P_1$  | 6     |

$r = 4 + 5 + 6 = 7$, known to nobody.

</details>

<details>
<summary>Example 3-of-5</summary>

| term  | computed by     | $r_T$ |
| ----- | --------------- | ----- |
| {0,1} | $P_2, P_3, P_4$ | 1     |
| {0,2} | $P_1, P_3, P_4$ | 2     |
| {1,2} | $P_0, P_3, P_4$ | 3     |
| {0,3} | $P_1, P_2, P_4$ | 4     |
| {1,3} | $P_0, P_2, P_4$ | 5     |
| {2,3} | $P_0, P_1, P_4$ | 6     |
| {0,4} | $P_1, P_2, P_3$ | 7     |
| {1,4} | $P_0, P_2, P_3$ | 8     |
| {2,4} | $P_0, P_1, P_3$ | 9     |
| {3,4} | $P_0, P_1, P_2$ | 10    |

$r = 1 + 2 + \dots + 10 = 11$, known to nobody.

</details>

### 1.3 MulRep

#### Syntax

$`\mathsf{MulRep}([\negthinspace[ x ]\negthinspace], [\negthinspace[ y ]\negthinspace]) \to \{xy\}`$. Local. On vectors, the additive share of $\sum_e x_e y_e$.

#### Protocol

```math
(xy)_i = \sum_{(A,B) \in \mathrm{pairs}_i} x_A\, y_B .
```

#### Correctness

$xy = \sum_{A, B} x_A y_B$ and the pairs partition all $(A, B)$.

#### Privacy

No message.

#### Use

The AND gate and the slice table of the check, over $\mathbb F_2$.

<details>
<summary>Example 2-of-3</summary>

$[\negthinspace[ a ]\negthinspace] = (1, 1, 1)$, $[\negthinspace[ b ]\negthinspace] = (0, 1, 0)$, $a = b = 1$.

| operator | $`\sum_{\mathrm{pairs}_i} a_A b_B`$       | share |
| -------- | ----------------------------------------- | ----- |
| $P_0$    | $a_1 b_2 + a_2 b_1 + a_2 b_2 = 0 + 1 + 0$ | 1     |
| $P_1$    | $a_0 b_0 + a_0 b_2 + a_2 b_0 = 0 + 0 + 0$ | 0     |
| $P_2$    | $a_0 b_1 + a_1 b_0 + a_1 b_1 = 1 + 0 + 1$ | 0     |

$`\{ab\} = (1, 0, 0)`$, sum $1 = ab$.

</details>

<details>
<summary>Example 3-of-5</summary>

$[\negthinspace[ a ]\negthinspace] = (1, 0, 0, 0, 0, 1, 0, 0, 1, 0)$, $[\negthinspace[ b ]\negthinspace] = (0, 0, 0, 0, 0, 0, 0, 0, 0, 1)$, $a = b = 1$. Only $a_{01}$, $a_{23}$, $a_{24}$ and $b_{34}$ are 1, so the table gives only the nonzero products.

| operator | nonzero $a_A b_B$ in $`\mathrm{pairs}_i`$ | share |
| -------- | ----------------------------------------- | ----- |
| $P_0$    | $a_{24} b_{34}$                           | 1     |
| $P_1$    | $a_{23} b_{34}$                           | 1     |
| $P_2$    | $a_{01} b_{34}$                           | 1     |
| $P_3$    | none                                      | 0     |
| $P_4$    | none                                      | 0     |

$`\{ab\} = (1, 1, 1, 0, 0)`$, sum $1 = ab$.

</details>

### 1.4 MulSh

#### Syntax

$`\mathsf{MulSh}(\langle x \rangle, \langle y \rangle) \to \{xy\}`$. Local. On vectors, the additive share of $\sum_e x_e y_e$.

#### Protocol

```math
(xy)_i = \lambda_i\, x_i\, y_i .
```

#### Correctness

$x_i y_i = (XY)(\alpha_i)$ with $\deg XY \le 2t - 2 = n - 1$, so $\sum_i \lambda_i x_i y_i = (XY)(0) = xy$.

#### Privacy

No message.

#### Use

The vector phase of the check, one multiplication per element.

<details>
<summary>Example 2-of-3</summary>

$\langle x \rangle = (142, 14, 135)$ with $x = 7$, $\langle y \rangle = (240, 247, 3)$ with $y = 4$, $\lambda = (1, 1, 1)$.

| operator | $\lambda_i x_i y_i$ | share |
| -------- | ------------------- | ----- |
| $P_0$    | $142 \cdot 240$     | 115   |
| $P_1$    | $14 \cdot 247$      | 253   |
| $P_2$    | $135 \cdot 3$       | 146   |

$`\{xy\} = (115, 253, 146)`$, sum $28 = 7 \cdot 4$.

</details>

<details>
<summary>Example 3-of-5</summary>

$\langle x \rangle = (143, 174, 42, 180, 48)$ with $x = 11$, $\langle y \rangle = (14, 38, 44, 152, 146)$ with $y = 4$, $\lambda = (1, 208, 208, 209, 209)$.

| operator | $\lambda_i x_i y_i$       | share |
| -------- | ------------------------- | ----- |
| $P_0$    | $1 \cdot 143 \cdot 14$    | 27    |
| $P_1$    | $208 \cdot 174 \cdot 38$  | 151   |
| $P_2$    | $208 \cdot 42 \cdot 44$   | 71    |
| $P_3$    | $209 \cdot 180 \cdot 152$ | 63    |
| $P_4$    | $209 \cdot 48 \cdot 146$  | 216   |

$`\{xy\} = (27, 151, 71, 63, 216)`$, sum $44 = 11 \cdot 4$.

</details>

### 1.5 Conv

#### Syntax

$\mathsf{Conv}([\negthinspace[ v ]\negthinspace]) \to \langle v \rangle$. Local.

#### Protocol

```math
v_i = \sum_{T : i \notin T} \psi_T(\alpha_i)\, v_T .
```

#### Correctness

$`V(X) = \sum_T v_T\, \psi_T(X)`$ has $\deg V \le t - 1$, $V(0) = v$, and $V(\alpha_i) = v_i$ since $\psi_T(\alpha_i) = 0$ for $i \in T$.

#### Privacy

No message.

<details>
<summary>Example 2-of-3</summary>

$[\negthinspace[ v ]\negthinspace] = (4, 5, 6)$, $v = 7$, $V(X) = 4(1 + X) + 5(1 + 141X) + 6(1 + 246X) = 7 + 137X$.

| operator | $`\sum_{T : i \notin T} \psi_T(\alpha_i)\, v_T`$ | $V(\alpha_i)$ |
| -------- | ------------------------------------------------ | ------------- |
| $P_0$    | $140 \cdot 5 + 247 \cdot 6 = 138 + 4$            | 142           |
| $P_1$    | $3 \cdot 4 + 246 \cdot 6 = 12 + 2$               | 14            |
| $P_2$    | $2 \cdot 4 + 141 \cdot 5 = 8 + 143$              | 135           |

</details>

<details>
<summary>Example 3-of-5</summary>

$[\negthinspace[ v ]\negthinspace] = (1, 2, \dots, 10)$, $v = 11$, $`V(X) = \sum_T v_T\, \psi_T(X) = 11 + 68X + 192X^2`$.

| operator | $`\sum_{T : i \notin T} \psi_T(\alpha_i)\, v_T`$ | $V(\alpha_i)$ |
| -------- | ------------------------------------------------ | ------------- |
| $P_0$    | $3 + 37 + 5 + 249 + 95 + 10$                     | 143           |
| $P_1$    | $2 + 10 + 3 + 250 + 86 + 9$                      | 174           |
| $P_2$    | $1 + 14 + 32 + 253 + 241 + 9$                    | 42            |
| $P_3$    | $15 + 18 + 9 + 7 + 241 + 86$                     | 180           |
| $P_4$    | $14 + 16 + 9 + 4 + 32 + 3$                       | 48            |

</details>

### 1.6 Reshare

#### Syntax

$`\mathsf{Reshare}(\{v\}) \to [\negthinspace[ v ]\negthinspace]`$. One round, $n(t-1)$ messages.

#### Protocol, round $\rho$

1. $[\negthinspace[ r ]\negthinspace] = \mathsf{Rand}(\rho, 0)$, $`\zeta_i = \sum_{j \ne i} \mathsf{PRG}(\mathrm{prss}_{ij}, \rho, 0)`$.
2. $P_i$ sends $`u_i = v_i + \zeta_i + \sum_{T \notin \mathcal C,\ \mathrm{owner}(T) = i} r_T`$ to $`\mathrm{holders}(T_i) \setminus \{i\}`$.
3. $v_{T_i} = u_i$, and $v_T = r_T$ for $T \notin \mathcal C$. Each holder of $T \in \mathcal C$ appends $v_T$ to its view $h_T$ (see 1.9).

#### Correctness

$\sum_i \zeta_i = 0$ (each pair stream is added twice), and each $r_T$, $T \notin \mathcal C$, is added twice. So the terms sum to
```math
\sum_T v_T = \sum_i u_i + \sum_{T \notin \mathcal C} r_T = \sum_i v_i = v .
```

#### Privacy

A coalition $D$ lacks only term $D$. The argument has two cases.

- If $D \notin \mathcal C$, then $r_D$ is unknown to $D$ and masks $\sum_{i \text{ honest}} u_i$. A stream with another honest operator masks each honest $u_i$.
- If $D = T_i$, then $u_i$ reaches honest operators only. Every other honest $u_j$ carries $`\mathsf{PRG}(\mathrm{prss}_{ji}, \rho, 0)`$, which is unknown to $D$.

#### Modes

- For $n = 3$, $\mathcal C = \mathcal T$ and there is no $r_T$. Each operator sends one bit per AND [AFL+16](https://eprint.iacr.org/2016/768).
- Collector mode is the default of the AND gates.
  - $u_i$ goes to one collector of a rotating $T^\star$, which forwards $v_{T^\star} = \sum_i u_i$.
  - It takes two rounds and uses less bandwidth for $t \ge 3$.
- Peer mode is the one-round form above for the AND gates. The check and $\mathsf{Rerand}$ always use it.

<details>
<summary>Example 2-of-3</summary>

$`\{v\} = (2, 7, 4)`$, $v = 1$. Pair streams $Z_{01} = 5$, $Z_{02} = 1$, $Z_{12} = 2$.

| operator | $\zeta_i$   | $u_i = v_i + \zeta_i$ | sends to | fills     |
| -------- | ----------- | --------------------- | -------- | --------- |
| $P_0$    | $5 + 1 = 4$ | $2 + 4 = 6$           | $P_2$    | $v_1 = 6$ |
| $P_1$    | $5 + 2 = 7$ | $7 + 7 = 0$           | $P_0$    | $v_2 = 0$ |
| $P_2$    | $1 + 2 = 3$ | $4 + 3 = 7$           | $P_1$    | $v_0 = 7$ |

$[\negthinspace[ v ]\negthinspace] = (7, 6, 0)$, sum $1 = v$.

</details>

<details>
<summary>Example 3-of-5</summary>

$`\{v\} = (2, 7, 4, 9, 5)`$, $v = 13$. The filled terms are {1,2}, {2,3}, {3,4}, {0,4} and {0,1}. Each other term has $v_T = r_T$, and its owner adds $r_T$ to $u_i$.

The pair streams $Z_{ij}$ and their sums $\zeta_i$ follow.

| $Z_{ij}$ | $j = 0$ | $j = 1$ | $j = 2$ | $j = 3$ | $j = 4$ | $\zeta_i$ |
| -------- | ------- | ------- | ------- | ------- | ------- | --------- |
| $i = 0$  |         | 5       | 1       | 6       | 3       | 1         |
| $i = 1$  | 5       |         | 2       | 8       | 4       | 11        |
| $i = 2$  | 1       | 2       |         | 7       | 9       | 13        |
| $i = 3$  | 6       | 8       | 7       |         | 6       | 15        |
| $i = 4$  | 3       | 4       | 9       | 6       |         | 8         |

The messages follow.

| operator | owned $r_T$  | $u_i = v_i + \zeta_i + r_T$ | sends to   | fills         |
| -------- | ------------ | --------------------------- | ---------- | ------------- |
| $P_0$    | $r_{13} = 8$ | $2 + 1 + 8 = 11$            | $P_3, P_4$ | $v_{12} = 11$ |
| $P_1$    | $r_{02} = 3$ | $7 + 11 + 3 = 15$           | $P_0, P_4$ | $v_{23} = 15$ |
| $P_2$    | $r_{14} = 9$ | $4 + 13 + 9 = 0$            | $P_0, P_1$ | $v_{34} = 0$  |
| $P_3$    | $r_{24} = 6$ | $9 + 15 + 6 = 0$            | $P_1, P_2$ | $v_{04} = 0$  |
| $P_4$    | $r_{03} = 1$ | $5 + 8 + 1 = 12$            | $P_2, P_3$ | $v_{01} = 12$ |

$[\negthinspace[ v ]\negthinspace] = (12, 3, 11, 1, 8, 15, 0, 9, 6, 0)$, sum $13 = v$.

</details>

#### Rerand

$`\mathsf{Rerand}([\negthinspace[ v ]\negthinspace]) = \mathsf{Reshare}(\{v\})`$ in peer mode, with $`v_i = \sum_{\mathrm{owner}(T) = i} v_T`$ and $c$ added by the owner of term $0$. Its output $[\negthinspace[ v' ]\negthinspace]$ has fresh terms before $\mathsf{OpenRep}$ [BBY23, §4.3](https://eprint.iacr.org/2020/1577).

The check covers the tuple $`([\negthinspace[ v ]\negthinspace], [\negthinspace[ 1 ]\negthinspace], [\negthinspace[ v' ]\negthinspace])`$ [GS20, Prot. 19](https://eprint.iacr.org/2020/134), where term $0$ of $[\negthinspace[ 1 ]\negthinspace]$ is $1$ and every other term is $0$.

### 1.7 OpenRep

#### Syntax

$\mathsf{OpenRep}([\negthinspace[ v ]\negthinspace]) \to v$ or abort. One round, $n\binom{n-1}{t-2}$ copies and $n(t-1)\binom{n-1}{t-2}$ hashes. It outputs the correct value or aborts, so no honest operator accepts a wrong value.

#### Protocol

The steps run for every term $T$ and every $P_j$, $j \in T$.

1. $\mathrm{owner}(T)$ sends $v_T$ to $P_j$. Every other holder of $T$ sends $`H(\texttt{"tlxmss-copy"} \,\Vert\, v_T)`$ to $P_j$.
2. $P_j$ aborts unless the hash of the copy equals every received hash.
3. $P_j$ outputs $v = c + \sum_T v_T$.

#### Correctness

At most $t - 1$ of the $t$ holders are corrupt, so an honest copy or an honest hash reaches $P_j$, and a wrong one aborts. This is the opening of [KPPS23, App. B](https://eprint.iacr.org/2022/675). Honest holders agree on their copies by 1.9.

#### Privacy

$\mathsf{OpenRep}$ opens only outputs of $\mathsf{Rerand}$, whose fresh terms reveal only $v$. Without it, an output linear in the PRF inputs has the terms $\mathrm{H16}(\texttt{"tlxmss-prf"} \,\Vert\, \mathrm{seed}_T \,\Vert\, x)$, which a later holder of the seeds recomputes.

#### Use

The outputs of a batch and PRF values, which are bit vectors. Bits have no Shamir sharing.

<details>
<summary>Example 2-of-3</summary>

$[\negthinspace[ v ]\negthinspace] = (4, 5, 6)$, $v = 7$. The table gives the two cases at $P_0$, which lacks term 0.

| case          | copy from $\mathrm{owner}(0) = P_1$ | hash from $P_2$ | check           | output          |
| ------------- | ----------------------------------- | --------------- | --------------- | --------------- |
| honest        | 4                                   | $H(4)$          | $H(4) = H(4)$   | $4 + 5 + 6 = 7$ |
| $P_1$ corrupt | 2                                   | $H(4)$          | $H(2) \ne H(4)$ | abort           |

</details>

<details>
<summary>Example 3-of-5</summary>

$[\negthinspace[ v ]\negthinspace] = (1, 2, \dots, 10)$, $v = 11$. The table gives the two cases at $P_0$, which lacks the four terms that contain 0.

| case          | term $T$ | $\mathrm{owner}(T)$ | copy | hashes from | check           |
| ------------- | -------- | ------------------- | ---- | ----------- | --------------- |
| honest        | {0,1}    | $P_2$               | 1    | $P_3, P_4$  | $H(1) = H(1)$   |
| honest        | {0,2}    | $P_1$               | 2    | $P_3, P_4$  | $H(2) = H(2)$   |
| honest        | {0,3}    | $P_4$               | 4    | $P_1, P_2$  | $H(4) = H(4)$   |
| honest        | {0,4}    | $P_3$               | 7    | $P_1, P_2$  | $H(7) = H(7)$   |
| $P_2$ corrupt | {0,1}    | $P_2$               | 2    | $P_3, P_4$  | $H(2) \ne H(1)$ |

In the honest case, $P_0$ outputs $1 + 2 + \dots + 10 = 11$. If $P_2$ is corrupt, $P_0$ aborts.

</details>

### 1.8 OpenSh

#### Syntax

$\mathsf{OpenSh}(\langle v \rangle) \to v$ or abort. One round, $n(n-1)$ messages. It outputs the correct value or aborts.

#### Protocol

1. $P_i$ sends $v_i$ to all.
2. $P_j$ takes $V$ through $v_0, \dots, v_{t-1}$ and aborts unless $v_t, \dots, v_{n-1}$ lie on $V$.
3. $P_j$ outputs $V(0)$.

#### Correctness

The $t$ honest points fix $V$, so a false point is off it.

#### Privacy

Only the output is revealed.

#### Use

Coins and the final values of the check, which are Shamir shares already.

<details>
<summary>Example 2-of-3</summary>

Received $(v_0, v_1, v_2) = (142, 14, 135)$.

| step                                            | computation                     | result        |
| ----------------------------------------------- | ------------------------------- | ------------- |
| $V$ through $v_0, v_1$, evaluated at $\alpha_2$ | $246 v_0 + 247 v_1 = 122 + 253$ | $135 = v_2$ ✓ |
| $V(0)$                                          | $247 v_0 + 246 v_1 = 244 + 243$ | $v = 7$       |

A corrupt $P_2$ sending any other $v_2$ aborts.

</details>

<details>
<summary>Example 3-of-5</summary>

Received $(v_0, \dots, v_4) = (143, 174, 42, 180, 48)$.

| step                                                 | computation                                | result        |
| ---------------------------------------------------- | ------------------------------------------ | ------------- |
| $V$ through $v_0, v_1, v_2$, evaluated at $\alpha_3$ | $7 v_0 + 9 v_1 + 15 v_2 = 128 + 169 + 157$ | $180 = v_3$ ✓ |
| $V$ through $v_0, v_1, v_2$, evaluated at $\alpha_4$ | $7 v_0 + 8 v_1 + 14 v_2 = 128 + 7 + 183$   | $48 = v_4$ ✓  |
| $V(0)$                                               | $v_0 + v_1 + v_2 = 143 + 174 + 42$         | $v = 11$      |

A corrupt $P_3$ or $P_4$ sending any other $v_3$ or $v_4$ aborts.

</details>

### 1.9 Coin and views (derived)

#### Syntax

$\mathsf{Coin}(\rho, k) \to r_0, \dots, r_{k-1}$ public. One round.

#### Protocol

```math
(r_0, \dots, r_{k-1}) = \mathsf{OpenSh}\big( \mathsf{Conv}( \mathsf{Rand}(\rho, 1) ) \big).
```
Here $\mathsf{Rand}(\rho, 1)$ gives $k$ elements of $\mathbb F_{192}$, and $\mathsf{OpenSh}$ opens all in the same round. These are $k$ calls of $\mathsf{Coin}$ of [GS20, Prot. 6](https://eprint.iacr.org/2020/134), and each call gives one element, as $F_{\mathrm{coin}}$ of [GS20, Functionality 5](https://eprint.iacr.org/2020/134) does. No two coins share $\rho$, and the $k$ values of one coin take different positions of its stream, so each value comes from an independent call to $F_{\mathrm{coin}}$.

The first coin of the check has $d + d'$ values, and each later coin has one value. An operator aborts when one of the 7 slice coins is $0$, and when the last coin $r$ is $0$ or $1$ [GS20, Prot. 15](https://eprint.iacr.org/2020/134), step 6.

A halving coin can be $0$ or $1$, as in the Lean model. [GS20, Prot. 11 and 12](https://eprint.iacr.org/2020/134) take it outside these nodes, and this is a difference. A uniform coin still misses a wrong step with probability at most $2 / 2^{192}$.

#### Security

The opening securely computes $F_{\mathrm{coin}}$ with abort [GS20, Lemma 3](https://eprint.iacr.org/2020/134).

- $\mathsf{Rand}$ is unknown to any coalition, and $\mathsf{OpenSh}$ outputs the correct value or aborts.
- A coin that checks reshared values opens in the round after the reshare, because a rushing operator sees the honest shares first.
- The protocol uses no Fiat-Shamir transform.

#### Views

The view $h_T$ of a held term is the list of the bits that 1.6 appends to it. The first coin of the check also gives $d' = \lceil \log_2 L \rceil$ weights $r_b$ after its $d$ coins. $L$ is the number of tuple bits plus 256 for each of the $m + 1$ reshares of the check, which bounds each view. The frame of the first halving step carries, from $P_i$ to each $P_j$,
```math
\mathrm{viewValue}(r, h_T) = \sum_k h_T[k] \prod_{b : \text{bit } b \text{ of } k \text{ is } 1} r_b \quad \text{for each } T \text{ that } P_i \text{ and } P_j \text{ hold}.
```

- An operator aborts at the end of that round unless each received value equals the value of its own view of $T$.
- So two honest holders with different copies abort before any secret-dependent value opens, with the pair-wise consistency of [BGIN20, §2.3.1](https://eprint.iacr.org/2020/1451) and the order of [BGIN20, §4.2](https://eprint.iacr.org/2020/1451).
- Two views of the same length that differ in one bit have the same value for at most $d' / 2^{192}$ of the fresh weights, because the value is a multilinear polynomial in $r$. The honest holders of a term run the same public program, so their views of it have the same length.
- [BGIN20, §2.3.1](https://eprint.iacr.org/2020/1451) and [CGH+18, Prot. 3.3](https://eprint.iacr.org/2018/570) compare a hash of the views. The value under the weights of a coin in place of the hash is a difference, and it needs no hash call.
- Only the holders of $T$ get its value.

## 2. Toy example - AND of 8 secret-shared bits

The inputs are $[\negthinspace[ b_0 ]\negthinspace], \dots, [\negthinspace[ b_7 ]\negthinspace]$, which are bits. The output is $b_0 \wedge \dots \wedge b_7$, which is public. The protocol runs three phases in order.

1. Seven AND gates run in $L = 3$ layers, and $\mathsf{Rerand}$ re-randomizes the output.
2. The check covers the seven gates and $\mathsf{Rerand}$.
3. The re-randomized output opens.

Every multiplication uses a building block of 1.2 to 1.9. Every message is sent by $\mathsf{Reshare}$, $\mathsf{OpenRep}$ or $\mathsf{OpenSh}$.

### 2.1 AND layers

$`[\negthinspace[ z^{(0)}_e ]\negthinspace] = [\negthinspace[ b_e ]\negthinspace]`$ for $e < 8$. For $\ell = 1, 2, 3$ and $g < 2^{3 - \ell}$, gate $g$ of layer $\ell$ computes
```math
[\negthinspace[ z^{(\ell)}_g ]\negthinspace] = \mathsf{Reshare}\Big( \mathsf{MulRep}\big( [\negthinspace[ z^{(\ell-1)}_{2g} ]\negthinspace],\ [\negthinspace[ z^{(\ell-1)}_{2g+1} ]\negthinspace] \big) \Big).
```
One round per layer. Each gate records its tuple
```math
\big( [\negthinspace[ x_e ]\negthinspace], [\negthinspace[ y_e ]\negthinspace], [\negthinspace[ z_e ]\negthinspace] \big) = \big( [\negthinspace[ z^{(\ell-1)}_{2g} ]\negthinspace], [\negthinspace[ z^{(\ell-1)}_{2g+1} ]\negthinspace], [\negthinspace[ z^{(\ell)}_g ]\negthinspace] \big), \qquad e = 0, \dots, 6 .
```
$\mathsf{Reshare}$ admits an additive error, so $z_e = x_e y_e$ is not yet guaranteed.

After the layers, $\mathsf{Rerand}$ takes one round. It records the tuple for $e = 7$.
```math
[\negthinspace[ z' ]\negthinspace] = \mathsf{Rerand}\big( [\negthinspace[ z^{(3)}_0 ]\negthinspace] \big), \qquad \big( [\negthinspace[ x_7 ]\negthinspace], [\negthinspace[ y_7 ]\negthinspace], [\negthinspace[ z_7 ]\negthinspace] \big) = \big( [\negthinspace[ z^{(3)}_0 ]\negthinspace], [\negthinspace[ 1 ]\negthinspace], [\negthinspace[ z' ]\negthinspace] \big)
```

### 2.2 Check

The seven gates and $\mathsf{Rerand}$ give $N = 2^m = 8$ tuples, $m = 3$. A batch with fewer tuples pads with $([\negthinspace[ 0 ]\negthinspace], [\negthinspace[ 0 ]\negthinspace], [\negthinspace[ 0 ]\negthinspace])$.

#### Setup

```math
(c_0, \dots, c_{m-1}) = \mathsf{Coin}, \qquad \beta_e = \prod_{k : e_k = 1} c_k \quad \text{for } e = \textstyle\sum_k e_k 2^k,
```
```math
\langle C \rangle = \mathsf{Conv}\Big( \sum_{e < N} \beta_e [\negthinspace[ z_e ]\negthinspace] \Big), \qquad \langle A \rangle = \big( \mathsf{Conv}( \beta_e [\negthinspace[ x_e ]\negthinspace] ) \big)_{e < N}, \qquad \langle B \rangle = \big( \mathsf{Conv}( [\negthinspace[ y_e ]\negthinspace] ) \big)_{e < N} .
```
The claim is $C = \sum_e A_e B_e$. It is true iff every $z_e = x_e y_e$, up to the probability that $\beta$ hides a difference.

#### Halving, $m$ times

With $h = \lvert A \rvert / 2$, $A_{\mathrm{lo}} = A[0{:}h]$, $A_{\mathrm{hi}} = A[h{:}2h]$, and the same for $B$, a halving computes
```math
\langle p_0 \rangle, \langle p_2 \rangle = \mathsf{Conv}\Big( \mathsf{Reshare}\big( \mathsf{MulSh}(\langle A_{\mathrm{lo}} \rangle, \langle B_{\mathrm{lo}} \rangle),\ \mathsf{MulSh}(\langle A_{\mathrm{lo}} + A_{\mathrm{hi}} \rangle, \langle B_{\mathrm{lo}} + B_{\mathrm{hi}} \rangle) \big) \Big),
```
```math
r = \mathsf{Coin},
```
```math
\langle C \rangle \leftarrow \langle p_0 \rangle + (\langle C \rangle + \langle p_2 \rangle)\, r + \langle p_2 \rangle\, r^2, \qquad \langle A \rangle \leftarrow \langle A_{\mathrm{lo}} \rangle + r (\langle A_{\mathrm{lo}} \rangle + \langle A_{\mathrm{hi}} \rangle), \qquad \langle B \rangle \leftarrow \langle B_{\mathrm{lo}} \rangle + r (\langle B_{\mathrm{lo}} \rangle + \langle B_{\mathrm{hi}} \rangle).
```
Each halving step takes two rounds. The inner product of the folded vectors is a quadratic polynomial in the challenge.

```math
P(X) = \sum_{e < h} \big( A_{\mathrm{lo}} + X (A_{\mathrm{lo}} + A_{\mathrm{hi}}) \big)_e \, \big( B_{\mathrm{lo}} + X (B_{\mathrm{lo}} + B_{\mathrm{hi}}) \big)_e
```

- $P(0) = p_0$.
- $P(1) = C + p_0$.
- The leading coefficient of $P$ is $p_2$.

So the new claim is $P(r) = \sum_e A_e B_e$ for the folded vectors. A wrong claim survives a step with probability at most $2/(\lvert \mathbb F \rvert - 2)$.

#### Final step

After $m$ halvings $\langle a \rangle = \langle A_0 \rangle$, $\langle b \rangle = \langle B_0 \rangle$ and the claim is $C = ab$. The final step computes
```math
\langle w_a \rangle = \mathsf{Conv}(\mathsf{Rand}), \qquad \langle w_b \rangle = \mathsf{Conv}(\mathsf{Rand}),
```
```math
\langle q_0 \rangle, \langle q_2 \rangle = \mathsf{Conv}\Big( \mathsf{Reshare}\big( \mathsf{MulSh}(\langle w_a \rangle, \langle w_b \rangle),\ \mathsf{MulSh}(\langle w_a \rangle + \langle a \rangle, \langle w_b \rangle + \langle b \rangle) \big) \Big),
```
```math
r = \mathsf{Coin},
```
```math
(u, v, w) = \mathsf{OpenSh}\Big( \langle w_a \rangle + r(\langle w_a \rangle + \langle a \rangle),\ \langle w_b \rangle + r(\langle w_b \rangle + \langle b \rangle),\ \langle q_0 \rangle + (\langle C \rangle + \langle q_0 \rangle + \langle q_2 \rangle)\, r + \langle q_2 \rangle\, r^2 \Big),
```
```math
\text{accept iff } uv = w .
```
The masked product is a quadratic polynomial in the challenge.

```math
Q(X) = \big( w_a + X (w_a + a) \big) \, \big( w_b + X (w_b + b) \big)
```

- $Q(0) = q_0$.
- $Q(1) = ab$.
- The leading coefficient of $Q$ is $q_2$.

The opened $w$ interpolates $Q$ with $Q(1)$ replaced by $C$. So $uv = w$ if and only if $C = ab$, except with probability $2/(\lvert \mathbb F \rvert - 2)$.

The opened $u = (1 + r) w_a + r a$ is uniform, because $r \ne 1$. So $a$ and $b$ stay hidden.

### 2.3 Open

```math
b_0 \wedge \dots \wedge b_7 = \mathsf{OpenRep}\big( [\negthinspace[ z' ]\negthinspace] \big).
```

### 2.4 Rounds

| phase       | building blocks                                    | rounds            |
| ----------- | -------------------------------------------------- | ----------------- |
| AND layers  | $L \times \mathsf{Reshare}$                        | $L = 3$           |
| rerand      | $\mathsf{Rerand}$                                  | 1                 |
| check setup | $\mathsf{Coin}$                                    | 1                 |
| halving     | $m \times (\mathsf{Reshare}, \mathsf{Coin})$       | $2m = 6$          |
| final step  | $\mathsf{Reshare}, \mathsf{Coin}, \mathsf{OpenSh}$ | 3                 |
| open        | $\mathsf{OpenRep}$                                 | 1                 |
| total       |                                                    | $L + 2m + 6 = 15$ |

## 3. Threshold leanXMSS

### 3.1 From the toy to the key generation

| toy              | Threshold leanXMSS                                                                                                                                                                                                                    |
| ---------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| 8 random bits    | the chain start $`F(x) = \bigoplus_T \mathrm{H16}(\texttt{"tlxmss-prf"} \,\Vert\, \mathrm{seed}_T \,\Vert\, x)`$, the threshold PRF of [BBDLN26](https://eprint.iacr.org/2026/2142), a $\mathsf{Rand}$ with chosen input, no message |
| 3 AND layers     | 3 Keccak-f[1600] per chain, 24 layers each, with the 1600 AND gates of $\chi$ in each layer                                                                                                                                           |
| 1 gate per layer | the gates of one layer for all 128 chains of a batch, in one $\mathsf{Reshare}$ round                                                                                                                                                 |
| the AND          | the chain end $y_3$, $y_1 \oplus F(x_1)$, $y_2 \oplus F(x_2)$ and a commitment to $F(A_{\mathrm{rnd}}(e))$, in both layers                                                                                                          |

These facts complete the table.

- The 3 Keccak-f[1600] of a chain form the WOTS chain of length 4 of [Wam26](https://github.com/TomWambsgans/sphincs.art/blob/9a528527d2d0ea41d2b3b322d2548c0828569a6d/leanXMSS.tex).
- Gates with a public operand are linear.
- With these outputs, a quorum of $t$ signers unmasks $y_p$ with no MPC, in both layers.

A ceremony is the batches of a public job list, and it opens every output. Each batch runs the AND layers, $\mathsf{Rerand}$, the check and the $\mathsf{OpenRep}$ of 2. The top tree and each bottom tree have the same jobs in their layer.

After the vote of bottom tree $b$, the first $t$ operators sign its root with top key $b$ as [`sign.md`, 3.7](sign.md#37-the-top-layer) gives, in 2 rounds with no MPC. The note, Section 2.1, gives the top keys no masks and signs the root in MPC. The masks of the top keys follow the idea of the note from [BBDLN26](https://eprint.iacr.org/2026/2142).

#### Setup

The seed generation deals $P$, $`\mathrm{seed}_T`$ and $K_{ij}$ once by the commit-reveal of [Wam26, Section 2.1](https://github.com/TomWambsgans/sphincs.art/blob/9a528527d2d0ea41d2b3b322d2548c0828569a6d/leanXMSS.tex) and one more round, the echo. A ceremony has no setup of its own, because $`\mathrm{seed}_T`$ and $K_{ij}$ are its PRSS keys. Each key and $P$ hash the tag $\texttt{"tlxmss-derive"}$ of 1.1.4, the phase, the kind and the revealed parts.

| round | seed generation, from $P_i$ to $P_j$                                                                                                |
| ----- | ----------------------------------------------------------------------------------------------------------------------------------- |
| 1     | $`\mathrm{com}_{i \to j} = H(\texttt{"tlxmss-commit"} \,\Vert\, 0 \,\Vert\, i \,\Vert\, j \,\Vert\, \mathrm{reveal}_{i \to j})`$, each of $0$, $i$ and $j$ one byte |
| 2     | its part of $P$, its parts of the shared terms in term order, and its pair part for $j$                                             |
| 3     | $H$ of all parts of $P$, and the echo hash                                                                                          |

- $P_j$ accepts a reveal only if it has the expected length and opens $`\mathrm{com}_{i \to j}`$. It aborts unless every echo equals its own.
- A commitment names its sender and receiver against copying [CF01](https://eprint.iacr.org/2001/055). A simulator extracts corrupt reveals from hash queries with this prefix [CDG+18](https://eprint.iacr.org/2018/165).

#### Session

Each ceremony starts with one session round, the protocol $\mathsf{init}$ of [BLR04, Section 2.2](https://eprint.iacr.org/2004/006) with each operator as the initiator.

1. $P_i$ sends to each $P_j$ the descriptor $D$ and a fresh value $r_i$ of 32 bytes. $D$ is the tree ($0$ for the top tree, $b + 1$ for bottom tree $b$), the count of the keys, the reshare mode and the batch size, each as `u64`.
2. $P_i$ aborts if a message is not $D \,\Vert\, r_j$. Else $`\mathrm{sid} = H(\texttt{"tlxmss-session"} \,\Vert\, D \,\Vert\, r_0 \,\Vert\, \dots \,\Vert\, r_{n-1})`$.

- The session id has the fresh value of each honest operator, so an honest operator uses it in one ceremony only. Two honest operators with one session id got their values from each other in one ceremony, unless $H$ collides.
- A coalition can give two honest operators different session ids. Then their PRG keys are different, but no argument shows that the check aborts. [BLR04](https://eprint.iacr.org/2004/006) also gives no agreement for a corrupt initiator.
- BLR04 concatenates the values and $D$, and a party checks its own value in the session id of the initiator. Here each operator computes the session id itself, so its own value is in it, and the hash makes it short.

#### Outputs for signing

Each tree also opens, for each key $e$, the values that [`sign.md`](sign.md) uses.
```math
\mathrm{cpk}_e[l] = \big( y_{l,1} \oplus F(x_{l,1}),\ y_{l,2} \oplus F(x_{l,2}),\ y_{l,3} \big), \qquad c_e = \mathrm{Th}\big( P,\ A_{\mathrm{rnd}}(e, 1),\ F(A_{\mathrm{rnd}}(e)) \,\Vert\, 0 \big)
```
The commitment $c_e$ fixes the randomizer value $F(A_{\mathrm{rnd}}(e))$, which stays secret until a quorum signs at $e$.

#### Vote

The seed generation and each whole run of a tree end with one vote on an assumed broadcast channel. The note and [GS20](https://eprint.iacr.org/2020/134) have no vote.

1. $P_i$ broadcasts $`h_i = H(\texttt{"tlxmss-vote"} \,\Vert\, \mathrm{kind} \,\Vert\, \mathrm{result}_i)`$, or the empty vote if its ceremony fails or passes `--time-limit`.
2. $P_i$ writes its output files only if each $h_j$ equals $h_i$. An empty vote stops the ceremony of each operator.

| ceremony        | public result in the vote                                               |
| --------------- | ----------------------------------------------------------------------- |
| seed generation | $P$                                                                     |
| top tree        | the leaves of the top tree and the root                                 |
| bottom tree $b$ | $b$, the rows of `cpk`, the commitments, the root and a zero top signature |

- The top signature follows the vote, so the vote has zero bytes in its place. No vote follows the top signature.
- The top vote does not cover the rows and the commitments of the top tree, as `voteTopBytes` of the Lean model. The honest operators agree on them because the check and $\mathsf{OpenRep}$ give each honest operator the correct opened values or an abort.
- The vote adapts [GL05, Section 1.5](https://eprint.iacr.org/2002/040), with a hash in the place of a bit, and the abort message of [GS20, Prot. 6](https://eprint.iacr.org/2020/134).
- All operators of a ceremony must run the same version of the code. Two versions with different vote contents give different votes, so the ceremony aborts at the vote.

#### Retry

A failed run of a tree is run again, with the same files and the same count of keys. Then correct outputs give the same tree. Before its vote, each operator locks bottom tree $b$ to the count and the root on disk, and it votes for the abort if the tree has another lock. So after a unanimous vote, each honest operator holds the lock of the same root, and the top key signs one root, as `signBottomOnce` of the Lean model. The lock stays after an abort. The code has no repair for different files, so all operators delete an `operator` file that only some hold.

#### Fewer keys

A ceremony generates only the keys of the leaves that the key covers: a sorted list of disjoint inclusive ranges $[(f_1, l_1), \dots, (f_r, l_r)]$ of the tree of height 32, at most 16 ranges and $2^{31}$ leaves (`src/ranges.rs`). With `--leaves` $2^b$ it is the single prefix $[(0, 2^b - 1)]$; `--range FIRST-LAST`, repeated, gives other ranges, and `tlxmss_dkg_new_ranges` does so through the C ABI. The note has full trees.

- **Surrogates.** A surrogate $`\mathrm{Th}(P,\ A_{\mathrm{sur}}(l, j),\ \varepsilon)`$ with the address type 16 (`wots::ADRS_SURROGATE`; leanXMSS uses 0, 1, 2, 5, 8, 9 and leanSPHINCS 3, 4, 6, 7, 8), level $l$ and index $j$ takes the place of each subtree with no key of the ranges. It is a hash of $P$ alone, so it stays public: anyone with the public key and the ranges can recompute the whole tree from the chain ends. Level $l$ of the tree holds each node whose subtree has a key, and its sibling, a surrogate if the sibling's subtree has none. This includes level 0, beside the edge of a range that starts on an odd leaf or ends on an even one.
- **Cost.** The MPC cost is per built leaf: the chain batches carry the chains of all ranges one after the other, so three ranges of 8 leaves cost what one range of 24 leaves costs. A range that is not aligned on a power of two adds at most one public surrogate at each of its two edges at each of the 32 levels, at most 64 hashes in the clear for each range, and no MPC.
- **Binding.** The descriptor $D$ of the session round binds the ranges. A prefix of $2^b$ keeps the descriptor $[0, 2^b, \mathrm{reshare}, \mathrm{batch}]$ of the time before the ranges, so its ceremony, its tree and its public key are the same. Any other key has $[1, r, f_1, l_1, \dots, f_r, l_r, \mathrm{reshare}, \mathrm{batch}]$: operators with other ranges abort in the session round. The vote does not repeat the ranges; the root depends on them through the positions of the leaves and of the surrogates.
- **Files.** The `prawns/ranges` file holds the ranges beside the tree, whose levels hold the nodes above level by level and whose rows follow range by range. The keystore and the SSZ cache carry the ranges too (README). All files are of format v0, unversioned until a key runs on a public devnet.
- **Layout.** `src/layout.rs` places the leaves of a distributed validator. `gasper-v0` (consensus-specs `pq`): the proof of possession at leaf 0 by convention, counted one-offs below $2^8$, the attestation of epoch $e$ at $2^{24} + (e - e_0)$ for the anchor epoch $e_0$, and four rare-duty classes (proposer, preferences, PTC, aggregate) with a counter region of $2^{16}$ each from $2^{30}$, planned or just in time. `orbit-v0` (`pq-orbit`): one-offs below $2^4$, no aggregate class, and an epoch-indexed attestation window for both roles, signed only when the validator is selected; a counted attestation class 4 at $2^{30} + 4 \cdot 2^{16}$ is off by default; proposer 4,096 and preferences 2,048 leaves for 8 weeks (at least the default; shorter keys keep that pace per epoch), and PTC is an epoch window of $L$ leaves (one per epoch of the key, as a validator holds at most one PTC seat per epoch), none for $L > 2^{16}$. A key covers the one-offs, its attestation leaves and a prefix of the region of each of its classes, by default the next power of two of $\lceil L \cdot 2^{14} / 246{,}544 \rceil$ leaves for a lifetime of $L$ epochs (from $2^8$ to $2^{16}$: $2^{14}$ for 3 years, 1,024 for the 8-week devnet lifetime).
- The lock of bottom tree $b$ holds its count, so an operator refuses another count.

### 3.2 Rounds and bandwidth

A batch of 128 chains has $L = 72$ AND layers and $m = 24$ halvings. Its check covers $`N = N_{\mathrm{and}} + N_{\mathrm{out}} \approx 1.4 \cdot 10^7`$ tuple bits, $`N_{\mathrm{and}} = 128 \cdot 3 \cdot 36{,}992`$ from the AND gates and $`N_{\mathrm{out}} = 128 \cdot 9 \cdot 64`$ from the $\mathsf{Rerand}$ of the nine output lanes. A chain step hashes `P || ADRSc || y`, 62 bytes: lanes 0 to 4 and the low 16 bits of lane 5 are public, the value `y` takes the high 48 bits of lane 5, lane 6 and the low 48 bits of lane 7, whose public part holds the first padding byte, and the output, truncated to 20 bytes by a public mask, is lanes 0 and 1 and the low 32 bits of lane 2. Each part shifts its value lanes by 16 bits into place, a linear step. (At bindings-v0.23.0, `P || ADRSc || y` was 58 bytes with `y` from the start of lane 5, the same three secret lanes and gates.) (At leanVM 2af6d8f a step was `P || A || y || LE128(chain)` with `y` in two lanes, $36{,}288$ gates.)

| phase      | building blocks                                                                                                       | rounds                        |
| ---------- | --------------------------------------------------------------------------------------------------------------------- | ----------------------------- |
| AND layers | $L \times \mathsf{Reshare}$                                                                                           | 72 (peer) or 144 (collector)  |
| rerand     | $\mathsf{Rerand}$                                                                                                     | 1                             |
| check      | $\mathsf{Coin}$, $m \times (\mathsf{Reshare}, \mathsf{Coin})$, $\mathsf{Reshare}$, $\mathsf{Coin}$, $\mathsf{OpenSh}$ | 52                            |
| open       | $\mathsf{OpenRep}$                                                                                                    | 1                             |
| total      |                                                                                                                       | 126 (peer) or 198 (collector) |

The coins of the check open $d + d' + m + 1$ values. A batch of 128 chains has $(d, d', m) = (18, 24, 24)$, so its coins send $16 \cdot 67 = 1072$ bytes from $P_i$ to each $P_j$. A batch of 128 commitments has $(17, 23, 23)$ and sends $16 \cdot 64 = 1024$ bytes. A partial batch sends at most as many.

A commitment batch has 24 AND layers and 76 (peer) or 100 (collector) rounds. A ceremony has no PRSS setup. A setup with commit, reveal and echo in each ceremony would add 3 rounds and $32 (s + 4)$ bytes from $P_i$ to each $P_j$, for $s$ shared terms. The session round of 3.1 takes 1 round and $8 + 32 + 32 = 72$ bytes from $P_i$ to each $P_j$ (length word, $D$ and $r_i$), plus a frame header of 16 bytes and the abort frame of its channel, and one hash.

| tree            | rounds in peer (collector) mode           | hashes in MPC                         | stored by each operator                    |
| --------------- | ----------------------------------------- | ------------------------------------- | ------------------------------------------ |
| top tree        | $1 + 126 + 1 = 128$ $(200)$               | $2^{16} \cdot (3 \cdot 58 + 1)$        | rows and commitments of $2^{16} \cdot (48 \cdot 58 + 16)$ bytes, 184 MB, and the Merkle levels |
| bottom tree $b$ | $1 + 126 + 1 + 2 = 130$ $(202)$           | $2^{16} \cdot (3 \cdot 58 + 1)$        | the same and the top signature             |

The terms are the session round, a chain batch, the vote and the top signature. They assume that all batches of a tree run at the same time. With `--concurrency 1`, a full top tree in peer mode takes $1 + 29{,}696 \cdot 126 + 512 \cdot 76 + 1 = 3{,}780{,}610$ rounds. The parts of the top signature are at most $16 (1 + 58) = 944$ bytes from each signer to each other operator, and it calls $H$ in the clear, as [`sign.md`, 3.6](sign.md#36-cost) gives. Each message also has a length word of 8 bytes and a frame header of 16 bytes, and each operator outside the quorum sends an empty message in both rounds.

The seed generation, the top tree and each bottom tree end with one vote round, as 3.1 describes. A yes vote is 40 bytes from $P_i$ to each $P_j$, and the two frame headers of its channel add 32 bytes. So the seed generation takes 4 rounds in the place of 3. The hash of the public result of a bottom tree, about 184 MB, takes about 0.2 s on the CPU of the benchmark, against about 1,100 s for the tree at 2-of-3.

The AND layers dominate the bandwidth.

- Peer mode sends $`(t-1) N_{\mathrm{and}}`$ bits per batch.
- Collector mode sends $`\frac{3t-3}{n} N_{\mathrm{and}}`$ bits per batch.
- $\mathsf{Rerand}$ sends $`(t - 1) N_{\mathrm{out}}`$ bits per batch in both modes.

So peer wins on rounds at 2-of-3 and ties on bandwidth, and collector wins on bandwidth from 3-of-5 on.

The formulas give the bandwidth of the AND layers that one operator sends for the 29,696 chain batches of a bottom tree, as the average over the operators in collector mode. The table uses the better mode of each group.

| group  | mode      | bandwidth per tree |
| ------ | --------- | ------------------ |
| 2-of-3 | peer      | 51.7 GB            |
| 3-of-5 | collector | 62.1 GB            |
| 4-of-7 | collector | 66.5 GB            |

A bottom tree is $2^{16} \cdot 58$ chains, 29,696 chain batches. Signing takes 2 rounds among $t$ signers, after the agreement of all operators on the message, and needs no MPC.

### 3.3 Security

The key generation targets the security of the trusted dealer of $\mathsf{KeyGen}$ [BBDLN26](https://eprint.iacr.org/2026/2142), with unanimous abort on an assumed broadcast channel for the vote, against a malicious adversary that statically corrupts up to $t - 1$ of the $n = 2t - 1$ operators. The four theorems of [`formal/ThresholdLeanXmssDkg/README.md`](../formal/ThresholdLeanXmssDkg/README.md), `dkgTreeSecurity`, `dkgCorrectness`, `dkgCompleteness` and `dkgSecurityPreservation`, cover the key generation of the Lean model, with a static coalition, synchronous rounds, a new session for each ceremony and hypotheses on the row circuits. They do not certify the Rust code.

The security argument follows the steps of [GS20](https://eprint.iacr.org/2020/134).

| step      | statement                                                                                                               | source                                             |
| --------- | ----------------------------------------------------------------------------------------------------------------------- | -------------------------------------------------- |
| AND gates | $\mathsf{MulRep}$ and $\mathsf{Reshare}$ securely compute $F_{\mathrm{mult}}$ up to an additive attack                  | [GS20, Lemma 4](https://eprint.iacr.org/2020/134)  |
| coins     | $\mathsf{Coin}$ securely computes $F_{\mathrm{coin}}$ with abort                                                        | [GS20, Lemma 3](https://eprint.iacr.org/2020/134)  |
| check     | the check securely computes $F_{\mathrm{multVerify}}$ with abort                                                        | [GS20, Lemma 11](https://eprint.iacr.org/2020/134) |
| one batch | a batch securely computes its outputs with abort in the $`\{F_{\mathrm{mult}}, F_{\mathrm{multVerify}}\}`$-hybrid model | [GS20, Thm. 2](https://eprint.iacr.org/2020/134)   |

The check misses a wrong tuple with probability at most $(d + 2(m+1)) / (2^{192} - 2) < 2^{-185}$, for $d = 18$ coins and $m = 24$ halvings. Two views of a term with the same length and a different bit pass the comparison of 1.9 with probability at most $d' / 2^{192} < 2^{-187}$, for $d' \le 24$ weights.

If the $M$ PRG keys of the pairs of a session id and a seed or a pair key that has a part of an honest operator are independent and uniform, two of them are the same 128-bit AES key with probability at most $M^2 / 2^{129}$. This bound is no lifetime budget. The coalition fixes its other keys alone, so they can be equal, and they hide nothing from it.

The argument assumes that AES-128 is a multi-key PRF on the hidden PRG keys. The budget $q$ counts oracle calls, not time.

The protocol differs from [GS20](https://eprint.iacr.org/2020/134) in three points, and each point needs its own argument.

- Replicated sharing [CDI05](https://doi.org/10.1007/978-3-540-30576-7_19) replaces Shamir sharing. So two honest holders of a term can hold different copies.
  - The comparison of the views of 1.9 aborts before any output opens.
  - [BGIN20, §2.3.1](https://eprint.iacr.org/2020/1451) and [CGH+18, Prot. 3.3](https://eprint.iacr.org/2018/570) compare the views with a hash.
- The outputs open with $\mathsf{OpenRep}$ of 1.7, the opening of a replicated sharing of [KPPS23, App. B](https://eprint.iacr.org/2022/675).
  - In the output phase of [GS20, Prot. 19](https://eprint.iacr.org/2020/134), the client checks the Shamir shares that it received and reconstructs the output.
  - The output bits here stay in a replicated sharing after $\mathsf{Rerand}$, so $\mathsf{OpenRep}$ opens them.
  - $\mathsf{Rerand}$ of 1.6 reshares each output first, and the check covers it.
- A batch targets security with selective abort in the sense of [GL05](https://eprint.iacr.org/2002/040), and only a whole run has unanimous abort.
  - In the functionalities of [GS20](https://eprint.iacr.org/2020/134), the honest parties get one common decision to continue or to abort.
  - In its protocols, a party decides from the messages that it received. [GS20, Prot. 15](https://eprint.iacr.org/2020/134), step 8, is a local check, and [GS20, Prot. 6](https://eprint.iacr.org/2020/134) also sends an abort message to the other parties.
  - Each operator decides in the same way in a batch. So one operator can reject an opening that another operator accepts.
  - The vote of 3.1 is unanimous. With the broadcast channel, all honest operators commit the same result or all abort, unless $H$ collides. The top signature and the write of the bottom file follow the vote.

The named commitments of 3.1 are not in the note [Wam26](https://github.com/TomWambsgans/sphincs.art/blob/9a528527d2d0ea41d2b3b322d2548c0828569a6d/leanXMSS.tex). The seeds and the pair keys are also the PRSS keys, as [CDI05](https://doi.org/10.1007/978-3-540-30576-7_19) uses one key for each term in each PRSS call and in the threshold PRF. The session id in each PRG key keeps the streams of two ceremonies apart.

#### Limits

| limit           | detail                                                                                                                     |
| --------------- | -------------------------------------------------------------------------------------------------------------------------- |
| broadcast       | The proof of concept has no broadcast channel and no clock for its rounds, and no proof covers that.                       |
| top signature   | No vote follows the top signature, so one operator can keep a bottom tree that another operator does not keep.             |
| coalition       | The argument covers one static coalition of at most $t - 1$ operators.                                                     |
| one at a time   | The argument covers no ceremonies or batches at the same time. The implementation runs batches at the same time.           |
| erasure         | An operator must erase its private ceremony state at the end of each ceremony, as [`sign.md`](sign.md#4-security) assumes. The implementation keeps that state in an explicit staging directory, apart from the output, which must be on RAM-backed or encrypted storage; its erasure (overwrite, sync, unlink) reports failure instead of ignoring it. An overwrite alone does not reach copy-on-write blocks, snapshots or flash remapping, so the storage requirement carries the claim. |
| fewer keys      | No proof covers a tree with fewer keys.                                                                                    |
| lock            | A lock stays after an abort. If no later ceremony gives its root, the tree gets no top signature.                          |
| store           | The code reads only a store that the same version of the code wrote.                                                       |
| recovery        | All operators stay online. An operator that stops in the first key generation can leave a store that the node refuses.     |

#### Differences from the Lean model

- The batches of a ceremony run at the same time, each on its channel. The Lean program runs them one after another.
- A stream label in a session is the channel, the round and the index, not `freshLabel`. A step draws only the streams that it uses, so the count of oracle calls differs from `prssRandomness`.
- A ceremony starts with the session round of [BLR04, Section 2.2](https://eprint.iacr.org/2004/006), and each PRG key hashes its session id. The Lean model labels the streams with the tree and the attempt, `sessionOf`, and its game gives the agreement on them.
- The terms are in the order of their bit sets, and a view has its columns gate first. The Lean model has `C.terms` and `layerGates`. The two holders of a term use one order, so the comparison holds, but the bytes of a view differ.
- The commitment batches start on a new channel after the chain batches, and a short batch has dummy SIMD instances. The Lean model cuts the joined `genKinds` into batches, so the counts of batches, rounds and check errors differ.
- $\mathsf{OpenRep}$ hashes the tag and the packed words. `openRepHeld` hashes the tag, the bit length as `u32` and the packed bits.
- $\mathsf{OpenSh}$ refuses a short share. `openSh` reads a missing share as zero.
- The top session has the quorum of the first $t$ operators, and each other operator combines the parts. `TopRequest` has any quorum and no other receiver.
- A failed top session writes no tree file, and a new start runs the ceremony and the session again. `signBottomOnce` stores the failure.
- An operator writes the lock of a bottom tree before the vote, and the lock stays after an abort. `heldTree` binds the first held tree after a successful vote, and `signBottomOnce` stores its result.
- The quorum of a top session sends its parts of round 1 before it checks the held commitment and before a codeword search can fail, as [`sign.md`, 3.7](sign.md#37-the-top-layer) gives. In these two cases, `topRequestAnswer` gives no part of round 1.
- A tree with fewer keys has surrogate nodes, and its vote hashes fewer leaves, rows and commitments. `treeGen` makes a full tree.
- The collector of a gate, the order of the tuples and the layout of the frames differ in public details from `reshareCollector`, `layerGates` and the typed messages of the Lean model.

## 4. Shapes other than $n = 2t - 1$

This section covers $t$-of-$n$ with $m = \lfloor (n-1)/2 \rfloor < t - 1$, of which 3-of-4 is the one that is tested
and benchmarked. It follows the BFT-shapes design note of 2026-12-07, which is not in this repository. Claims marked [arg]
are argued here with no proof and need review. The Lean proofs in [`formal/`](../formal) do not cover two sharings or
the conversion.

### 4.1 Two sharings

| symbol | meaning | 3-of-4 |
| --- | --- | --- |
| $\mathcal S$ | the signing terms, all $S$ with $\lvert S \rvert = t - 1$, held by the $n - t + 1$ operators outside | 6 pairs, 2 holders each |
| $m$ | the MPC privacy threshold $\lfloor (n-1)/2 \rfloor$, the Shamir degree | 1 |
| $\mathcal T$ | the MPC terms, all $T$ with $\lvert T \rvert = m$, held by $n - m$ operators | $\{0\}, \dots, \{3\}$, 3 holders each |
| $k_S$ | the signing seed, the key of the PRF of PRAWNS | 3 per operator |
| $k^M_T$ | the MPC key, the PRSS key of $\mathsf{Rand}$, the reshares, the coins and the conversion masks | 3 per operator |

- Signing keeps PRAWNS on $\mathcal S$ (`Group`). Any $t$ operators hold every signing term, because $\lvert S \rvert <
  t$, and $\mathsf{Eval}$ gives each term to its first holder in the quorum for any $n$.
- The MPC runs on $\mathcal T$ (`MpcGroup`). The signing sharing cannot multiply: in 3-of-4 the terms $\{0,1\}$ and
  $\{2,3\}$ have no common holder.
- When $m = t - 1$ the two are the same set, the MPC keys are the signing seeds, and nothing below sends a byte. The code
  keeps the messages, the files and the rounds of $n = 2t - 1$ unchanged, and so of 2-of-4 too.
- The DKG supports $t$-of-$n$ only if $t - 1 \ge m$ (an MPC term in each signing term) and $n - t + 1 > m$ (an honest
  holder of each signing term). So it refuses 5-of-6, whose integrity gap Section 4 of the design note describes, and
  every other shape that fails the second condition, except 5-of-7, which it accepts with that gap (4.7). In every supported shape $t - 1 - m \le n - 2m - 1 \le 1$, so a signing term has at most one receiver
  below.

### 4.2 Seed generation

The commit-reveal and echo of 3.1 run as before, with more parts.

- $P_i$ reveals to $P_j$ its part of $P$, its parts of the signing terms that both hold, its parts of the MPC terms that
  both hold, and its pair part. In 3-of-4 that is $32 + 32 \cdot (1 + 2) + 32 = 160$ B.
- $k^M_T$ derives with the kind byte 3, so it never equals a signing seed even where two holder sets coincide.
- The echo hashes the shared signing seeds, then the byte 3 and the shared MPC keys. A split MPC part aborts at the echo
  between two honest holders [arg, as for the seeds].
- The vote of the seed generation also has $n$ and $t$, and so does the descriptor of the session round, so operators
  with other shapes abort.
- The operator file (with the header $[\mathtt{0x80} \mid t, i, n]$) and the keystore (an SSZ `ThresholdShare` with `t`, `n` and `index`) hold only $k_S$ and $K_{ij}$. The
  MPC keys are ceremony state: a retry of the tree needs them, so they stay in `prawns/mpc_keys` until the unanimous
  vote on the tree, and then the operator overwrites and deletes the file. A coalition that corrupts an operator later
  finds only the signing seeds and the pair keys, and faces the bound $t - 1$ (design note, Section 1.2). An overwrite
  is not guaranteed to destroy the data on an SSD or a journaled or copy-on-write filesystem, which can keep the old
  blocks. The process zeroes the MPC keys, the seeds, the pair keys and the VRF seed in memory on drop (`zeroize`), but
  not copies outside its control: the stack, swap, the upstream VRF key and the KDF working memory.

### 4.3 The conversion

The batch knows its PRF inputs in advance: $x_{l,0}, x_{l,1}, x_{l,2}$ of each chain, or $A_{\mathrm{rnd}}(e)$ of each
key. For each signing term $S$ the code fixes in public a correction term $T^\star_S \subseteq S$ with $\lvert
T^\star_S \rvert = m$, its receivers $R_S = S \setminus T^\star_S$, and a sender $d_S \in \mathrm{holders}(S)$, both
by `balance`. Then $\mathrm{holders}(T^\star_S) = \mathrm{holders}(S) \cup R_S$.

1. Each holder of $S$ computes $f_S(x) = \mathrm{H16}(\texttt{"tlxmss-prf"} \,\Vert\, k_S \,\Vert\, x)$, as
   $\mathsf{Eval}$ does.
2. For each other MPC term $T \subseteq S$, the holders of $T$ draw the mask $r_{T,S}(x)$ from the stream of
   $k^M_T$ under the tag $\texttt{"tlxmss-convert"}$, the session id, and a label of the batch channel, $S$ and the
   position, at the words of the instance. The holders of $S$ hold every such $T$.
3. The holders of $S$ compute $c_S(x) = f_S(x) + \sum_T r_{T,S}(x)$.
4. $d_S$ sends $c_S$ of all inputs of the batch to $R_S$ in one round at the start of the batch. A frame of another
   length aborts its receiver.
5. Term $T^\star_S$ takes $c_S$, each other $T \subseteq S$ takes $r_{T,S}$, and each $T \not\subseteq S$ takes $0$.
   The sum over $S$ is the replicated sharing $[\negthinspace[ F(x) ]\negthinspace]$ on $\mathcal T$.
6. Each holder of $T^\star_S$ appends its copy of $c_S$, its own or the received one, to the view $h_{T^\star_S}$ of
   1.9, each correction in its own place.

The 3-of-4 table of the code:

| $S$ | holders | $T^\star_S$ | receiver | masked | $d_S$ |
| --- | --- | --- | --- | --- | --- |
| {0,1} | 2, 3 | {1} | 0 | {0} | 2 |
| {0,2} | 1, 3 | {0} | 2 | {2} | 3 |
| {1,2} | 0, 3 | {2} | 1 | {1} | 3 |
| {0,3} | 1, 2 | {0} | 3 | {3} | 1 |
| {1,3} | 0, 2 | {3} | 1 | {1} | 0 |
| {2,3} | 0, 1 | {3} | 2 | {2} | 0 |

- **Cost.** No AND gate is added. A batch has one more round, 199 and 91 in collector mode, and the corrections are
  $\binom{n}{t-1}(t-1-m)/n \cdot 16$ B per input per operator on average, 24 B in 3-of-4.
- **Consistency [arg].** A holder of $T^\star_S$ is a holder of $S$ or a receiver. With $\lvert D \rvert \le m < n - t
  + 1$, some holder of $S$ is honest, and its copy of $c_S$ is the true one. The views of $T^\star_S$ are compared
  between every two holders at slice step 0 of the check, before anything opens. So a wrong $f_S$, a wrong copy sent by
  $d_S$ or a wrong copy kept by a holder makes two honest views differ and aborts. Each correction has its own place in
  the view: in the table, $P_0$ sends both corrections into $\{3\}$, to $P_1$ and to $P_2$. With the sum of the two in
  the view, the same change to both would leave the two receivers equal, and the change would pass. A receiver that uses
  another copy than its view in the MPC only adds an error, which the check catches as for any copy.
- **Privacy [arg].** Fix $S$, $x$ and $D$ with $\lvert D \rvert \le m$. If $D$ meets $\mathrm{holders}(S)$, it knows
  $f_S(x)$ anyway. Else $D \subseteq S$, and $D$ lacks every MPC term that contains $D$. A receiver $r \in R_S$ lacks
  $k^M_T$ for the term $T \ni r$ in $S$, which is masked because $r \notin T^\star_S$. So $c_S$ is uniform to $D$. The
  masks are fresh for each $(S, x, \mathrm{sid})$, so the corrections that $D$ receives are independent of the honest
  values. A shared mask would leak: in the table, $P_1$ receives $c_{12}$ and $c_{13}$, both masked on $\{1\}$, and one
  mask for both would give it $f_{12} + f_{13}$. After the conversion the run is the pipeline of 1 to 3 on a valid
  $m$-private sharing.
- **Two operators** in 3-of-4 hold every MPC term and read every wire, passively. That is the bound $m = 1$ of the
  README, and the conversion adds nothing to it.

### 4.4 The building blocks and the check at $n \ne 2m + 1$

The open question of the design note is whether the check of [GS20](https://eprint.iacr.org/2020/134), as `check.rs`
runs it, needs $n = 2m + 1$. It does not. Each place that uses the shape is listed here, for degree $m$ over $n \ge 2m
+ 1$ points.

| block | what it uses | holds because | 3-of-4 |
| --- | --- | --- | --- |
| $\mathsf{Conv}$ | $\psi_T$ of degree $\lvert T \rvert = m$ with $\psi_T(0) = 1$, zero on $T$ | the share of $P_i$ is $V(\alpha_i)$ for $V = \sum_T v_T \psi_T$, $\deg V \le m$, $V(0) = v$; no use of $n$ | degree 1 |
| $\mathsf{MulSh}$ | $\sum_i \lambda_i X(\alpha_i) Y(\alpha_i) = (XY)(0)$ | $\lambda$ are the Lagrange weights at 0 over all $n$ points, exact for degree $\le n - 1$, and $\deg XY \le 2m \le n - 1$ | $2 \le 3$, one point to spare |
| $\mathsf{MulRep}$ | a common holder of each pair $(A, B)$ | $\lvert A \cup B \rvert \le 2m < n$ | 2 of 4 operators |
| $\mathsf{OpenSh}$ | the first $m + 1$ shares fix the polynomial, and the other $n - m - 1$ must lie on it | the $n - m \ge m + 1$ honest shares fix $V$, so $\le m$ wrong shares lie off it | 2 checks |
| $\mathsf{OpenRep}$ | an honest copy or hash of each term reaches each member | $n - m > m$ holders | 3 holders |
| $\mathsf{Reshare}$, peer | $T_i = \{i+1, \dots, i+m\}$ distinct, $i \notin T_i$ | the two cases of 1.6 hold for each $T \supseteq D$ | $T_i = \{i+1\}$, all 4 terms filled |
| $\mathsf{Reshare}$, collector | the collector of $T^\star$ holds it, rotated over its $n - m$ holders | as 1.6 | 3 rounds of rotation |
| views | every two holders of a term compare | at least $n - m \ge 2$ holders | 3 pairs per term |

The check (GS20, Protocols 13, 14, 15 and 17) is built from these blocks alone: $\mathsf{Conv}$ of the additive
values, $\mathsf{MulSh}$ of two degree-$m$ sharings, the peer reshare, $\mathsf{OpenSh}$ and the coins
$\mathsf{OpenSh}(\mathsf{Conv}(\mathsf{Rand}))$. The soundness of GS20 needs that the semi-honest gate is secure up to
an additive attack, which holds for the replicated sharing of any adversary structure of sets of size $\le m$ with $2m
< n$ (Q2) [CDI05](https://doi.org/10.1007/978-3-540-30576-7_19); that the honest shares of a degree-$m$ sharing fix its
value; and that $n$ points fix a product of degree $2m$. A corrupt operator's Shamir share enters only its own
additive term $\lambda_i x_i y_i$, so any deviation there is an additive error, as in GS20. None of this needs $n =
2m + 1$, which only makes $\deg XY = n - 1$ tight; at $n > 2m + 1$ the products are overdetermined, and nothing reads
the spare points. The bound $(d + 2(R+1))/(2^{192} - 2)$ is unchanged [arg].

The code needed three changes for this: the collector rotation runs over $n - m$ holders (with $t$ it never reached the
third holder at 3-of-4, which only skewed the loads), the peer terms have $m$ members, and $\mathsf{OpenSh}$
interpolates on $m + 1$ points. The tests run the honest check, an additive error, a wrong tuple copy, a split view, a
split collector forward, a wrong output copy and an off-polynomial coin at 3-of-4 in both reshare modes, and each
deviation aborts.

### 4.5 Signing at 3-of-4

- Signing is unchanged: a signer uses its $\binom{n-1}{t-1}$ signing seeds and $n - 1$ pair keys, never the MPC keys.
- Line 8 of [BBDLN26, Fig. 3](https://eprint.iacr.org/2026/2142), $t > (n + \lvert D \rvert)/2$, holds for
  $\lvert D \rvert \le 2t - n - 1$, which is $1 = m$ at 3-of-4. Two quorums of 3 among 4 share two operators, one of
  them honest, and its record of the leaf stops a second message. So 3-of-4 needs no agreement layer for its
  unforgeability bound; see [`sign.md`, 4](sign.md#4-security).
- The acknowledgements of the proof of concept keep $f = \lfloor n/2 \rfloor$, so $Q = 4$ at 3-of-4. With $Q = 3$, a
  coalition of $t - 1 = 2$, the bound after the MPC keys are erased, could certify two messages at one leaf with two
  different honest operators.

### 4.6 Traffic and time at 3-of-4

At leanVM bindings-v0.24.0-beta.1 ($N = 20$, $V = 80$), the model gives 1,419,008 B per leaf per operator in collector
mode: 1,392,980 B for the $80 \cdot 3 \cdot 36{,}992 + 36{,}992$ AND gates of a leaf at 1.25 bits per AND per operator,
11,568 B for $\mathsf{Rerand}$, 5,784 B for $\mathsf{OpenRep}$ (723 output lanes a leaf) and 8,676 B for the
corrections. A run of `bench/run.py --t 3 --n 4 --leaves 256 --concurrency 4` (at `nice -n 19`, commit `be290a3`)
measures 1,423,845 B per leaf on average (min 1,420,637, max 1,427,053), 0.34% above the model and 1.112 times the
run at bindings-v0.23.0, with the same rounds (199 / 101). The check over $\mathbb F_{192}$ sends 1.5 times its
bytes over $\mathbb F_{128}$ (9,408 B against 6,272 B a batch of 128 chains at 3-of-4), still a small part of a batch.

At leanVM bindings-v0.23.0 ($N = 18$, $V = 72$), the model gave 1,277,696 B per leaf per operator in collector mode:
1,254,260 B for the $72 \cdot 3 \cdot 36{,}992 + 36{,}992$ AND gates of a leaf at 1.25 bits per AND per operator, 10,416 B
for $\mathsf{Rerand}$, 5,208 B for $\mathsf{OpenRep}$ (651 output lanes a leaf) and 7,812 B for the corrections. A run of
`bench/run.py --t 3 --n 4 --leaves 256 --concurrency 4` measured 1,280,614 B per leaf on average (min 1,277,726, max
1,283,502), 0.23% above the model and 1.153 times the run of the build at $N = 16$, $V = 64$ below, with the same
rounds (199 / 101).

At leanVM 2af6d8f ($N = 16$, $V = 64$) the design note modelled 1,108,206 B per leaf per operator in collector mode:
1,094,310 B for the AND gates at 1.25 bits per AND per operator, 6,176 B for $\mathsf{Rerand}$, 3,088 B for
$\mathsf{OpenRep}$ and 4,632 B for the corrections.

One run of `bench/run.py --t 3 --n 4` at commit `1a1decb`, on one host of 12 vCPUs shared by the four operators and
a fuzz job (load about 12), in collector mode with batches of 128 chains and 24 in flight, no link emulation:

| leaves | wall time | rounds (chains / keys) | sent per leaf per operator (min / mean / max) | peak RSS per operator |
| ---: | ---: | --- | --- | --- |
| 1,024 | 24.9 s | 199 / 101 | 1,109,134 / 1,110,804 / 1,112,734 B | 0.82–0.91 GB |
| 4,096 | 89.4 s | 199 / 101 | 1,109,134 / 1,110,804 / 1,112,734 B | 0.90–1.04 GB |

- The mean is 0.24% above the model. The residual is the check, the coins, the session, the vote and the frames, as the
  note's 0.18% at 2-of-3.
- Against the measured 883,199 B of 2-of-3 it is 1.26×, almost all of it the reshare of the AND gates for even $n$.
- pqdv's `_gb_per_tree(4, 1, 64)` gives 662,730 B per leaf, which understates by 40%, as the note says.
- The signatures at 4 leaves of each run pass `verify`.

### 4.7 The accepted gap at 5-of-7

5-of-7 fails $n - t + 1 > m$: each signing term of 4 operators has $3 = m$ holders. The DKG accepts it anyway
(`ACCEPTED_GAP_SHAPES`) [arg].

- **What a coalition can do.** Only a coalition $D$ of exactly the 3 holders of one signing term $S_D$ (the 4 others)
  can use the gap. They hold every copy of $f_{S_D}$, so they can enter a changed value at chosen addresses; every view
  of the MPC term agrees, and no operator aborts. The honest operators still end with one consistent key. At a planted
  address the public rows and commitments are not those of the seeds: a signing there fails, unless $D$ undoes its
  change in its own parts.
- **What the claim covers.** 5-of-7 targets two faulty operators under a fixed membership and static corruption
  model. The honest-holder condition holds for two faults; the guarantee first ceases at three, the maximum this static
  ceremony model considers. Larger coalitions, adaptive corruption and simultaneous extra outages are outside the claim.
  Three operators are also past the shape's runtime bounds:
  - $S_D$ has 3 holders, so every quorum of 5 contains a member of $D$, which supplies $S_D$'s part. PRAWNS has no
    robustness, so $D$ can already make any signature fail, or succeed only with its help, without the gap.
  - Three operators exceed the two that 5-of-7 can lose and stay live, and three equivocators can already get two
    messages signed at one leaf.
- **What it doesn't give.** Privacy holds ($D$ already knows $f_{S_D}$), honest copies stay consistent, and no
  operator outside $D$ can use the gap. A coalition of two can't use it at all.
- **What remains different.** A completed ceremony outside the bound may leave some duties unable to sign reliably.
  That isn't the same as a failed ceremony or a refusal at signing time: detection, recovery and audit differ, and a
  missing signature is no proof that a planted leaf was never used. Keep durable state after an uncertain completion.
- **The alternative,** the PRF evaluated inside the MPC for these terms, would give full integrity up to m at about 35
  times the key-generation traffic. It isn't adopted.
- **5-of-6 stays refused.** It tolerates one Byzantine operator, as 4-of-6 does with no gap, and its signing terms would
  need two receivers in the conversion.
- The test `three_colluders_who_hold_every_copy_of_a_5_of_7_signing_term_plant_a_value_that_no_honest_operator_sees`
  shows the planted key: no abort, one consistent key among all operators, different from the key of the seeds.

## References

| key                                                                                                             | reference                                                                                                                                                                                                         |
| --------------------------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| [AFL+16](https://eprint.iacr.org/2016/768)                                                                      | T. Araki, J. Furukawa, Y. Lindell, A. Nof, K. Ohara. High-Throughput Semi-Honest Secure Three-Party Computation with an Honest Majority. CCS 2016. [ePrint 2016/768](https://eprint.iacr.org/2016/768)            |
| [BBDLN26](https://eprint.iacr.org/2026/2142)                                                                    | D. Boneh, B. Bünz, J. D., Y. Litchev, K. Nazirkhanova. PRAWNS: Threshold Hash-Based Signatures from Threshold PRFs. [ePrint 2026/2142](https://eprint.iacr.org/2026/2142)                                         |
| [BBY23](https://eprint.iacr.org/2020/1577)                                                                      | A. Baccarini, M. Blanton, C. Yuan. Multi-Party Replicated Secret Sharing over a Ring with Applications to Privacy-Preserving Machine Learning. PoPETs 2023. [ePrint 2020/1577](https://eprint.iacr.org/2020/1577) |
| [BLR04](https://eprint.iacr.org/2004/006)                                                                       | B. Barak, Y. Lindell, T. Rabin. Protocol Initialization for the Framework of Universal Composability. [ePrint 2004/006](https://eprint.iacr.org/2004/006) |
| [Can00](https://eprint.iacr.org/1998/018)                                                                       | R. Canetti. Security and Composition of Multiparty Cryptographic Protocols. Journal of Cryptology 2000. [ePrint 1998/018](https://eprint.iacr.org/1998/018)                                                       |
| [CDI05](https://doi.org/10.1007/978-3-540-30576-7_19)                                                           | R. Cramer, I. Damgård, Y. Ishai. Share Conversion, Pseudorandom Secret-Sharing and Applications to Secure Computation. TCC 2005. [doi:10.1007/978-3-540-30576-7_19](https://doi.org/10.1007/978-3-540-30576-7_19) |
| [CDG+18](https://eprint.iacr.org/2018/165)                                                                      | J. Camenisch, M. Drijvers, T. Gagliardoni, A. Lehmann, G. Neven. The Wonderful World of Global Random Oracles. EUROCRYPT 2018. [ePrint 2018/165](https://eprint.iacr.org/2018/165)                                |
| [CF01](https://eprint.iacr.org/2001/055)                                                                        | R. Canetti, M. Fischlin. Universally Composable Commitments. CRYPTO 2001. [ePrint 2001/055](https://eprint.iacr.org/2001/055)                                                                                     |
| [CGH+18](https://eprint.iacr.org/2018/570)                                                                      | K. Chida, D. Genkin, K. Hamada, D. Ikarashi, R. Kikuchi, Y. Lindell, A. Nof. Fast Large-Scale Honest-Majority MPC for Malicious Adversaries. CRYPTO 2018. [ePrint 2018/570](https://eprint.iacr.org/2018/570)     |
| [GL05](https://eprint.iacr.org/2002/040)                                                                        | S. Goldwasser, Y. Lindell. Secure Multi-Party Computation without Agreement. Journal of Cryptology 2005. [ePrint 2002/040](https://eprint.iacr.org/2002/040)                                                      |
| [GRW18](https://eprint.iacr.org/2018/216)                                                                       | S. D. Gordon, S. Ranellucci, X. Wang. Secure Computation with Low Communication from Cross-Checking. ASIACRYPT 2018. [ePrint 2018/216](https://eprint.iacr.org/2018/216)                                          |
| [GS20](https://eprint.iacr.org/2020/134)                                                                        | V. Goyal, Y. Song. Malicious Security Comes Free in Honest-Majority MPC. [ePrint 2020/134](https://eprint.iacr.org/2020/134)                                                                                      |
| [KPPS23](https://eprint.iacr.org/2022/675)                                                                      | N. Koti, S. Patil, A. Patra, A. Suresh. MPClan: Protocol Suite for Privacy-Conscious Computations. Journal of Cryptology 2023. [ePrint 2022/675](https://eprint.iacr.org/2022/675)                                |
| [MR18](https://eprint.iacr.org/2018/403)                                                                        | P. Mohassel, P. Rindal. ABY3: A Mixed Protocol Framework for Machine Learning. CCS 2018. [ePrint 2018/403](https://eprint.iacr.org/2018/403)                                                                      |
| [Wam26](https://github.com/TomWambsgans/sphincs.art/blob/9a528527d2d0ea41d2b3b322d2548c0828569a6d/leanXMSS.tex) | T. Wambsgans. leanXMSS candidate. [github.com/TomWambsgans/sphincs.art/leanXMSS.tex](https://github.com/TomWambsgans/sphincs.art/blob/9a528527d2d0ea41d2b3b322d2548c0828569a6d/leanXMSS.tex)                      |