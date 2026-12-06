# Threshold leanXMSS

One machine that holds a leanXMSS key can sign alone, and one break of that machine gives the key away.
Threshold leanXMSS splits the key among `n = 2t - 1` operators.
An honest quorum of `t` operators can produce a signature, and the aim is that an adversary with `t - 1` corrupt operators cannot forge one.
The result is a plain leanXMSS signature, so a verifier needs no change.

A leanXMSS key derives each of its secret values from one seed, by a PRF on a public point.
The threshold scheme puts a threshold PRF `F` in the place of that PRF.
There is one seed for each set `T` of `t - 1` operators, and the operators outside `T` hold it.
`F(x)` is the sum of the hashes of `x` under all the seeds.
A coalition of `t - 1` operators lacks the seed of its own set, and a quorum of `t` operators holds every seed.
An operator opens only its share of a value, under masks that cancel when a quorum combines the shares.

This folder is the scheme with a trusted dealer, which draws the seeds, builds the trees and gives each operator its keys.
The library code is a model of the Rust crate in `src/`, on the types and the algorithms of `EthLib/Cryptography/Xmss/`.
It imports Mathlib and VCVio, so it is a model for the proofs and not a specification that runs alone.

## Source

The scheme is the note "leanXMSS candidate" by Tom Wambsgans, in [`doc/leanXMSS.pdf`](../../doc/leanXMSS.pdf).
Its Sections 2.1 and 2.2 give the trees and their public data, and its Section 2.3 gives the two signing rounds.
The threshold PRF, the trusted dealer and the security game follow PRAWNS, "Threshold Hash-Based Signatures from Threshold PRFs", [ePrint 2026/2142](https://eprint.iacr.org/2026/2142), Sections 3.1 and 5 and Definition 3.2 with Figure 3.
The protocol of the Rust crate is in [`doc/sign.md`](../../doc/sign.md), which also defines the parts that the note and the paper do not give.
The form of the game, its two budgets and the random-permutation model come from EthLib, `EthLib/Cryptography/Proofs/SufCma.lean` and `SufCma/Permutation.lean`.

## Choices this module makes

The note and PRAWNS leave some points open, and the scheme differs from PRAWNS in others.
The doc comment of each claim names its adaptations with their sources.

- The committee has `n = 2t - 1` operators, as the note gives for its key generation without a dealer.
  The trusted dealer of the note, Section 2.2, has `n = 3f + 1` and `t = 2f + 1`, and for `f >= 1` no claim covers that committee.
- A signature takes two rounds with one quorum, as in the note, Section 2.3.
  Round 1 opens the shares of the randomizer value.
  Round 2 finds the codeword and opens the shares of the chain values.
  A request with the same message can repeat, which gives the adversary more choices.
- The first accepted round-1 request at a leaf index fixes the message of that index for all honest operators.
  PRAWNS, Figure 3, line 8, has a bound on the signers in its place, and that bound fails for `n = 2t - 1` with one corrupt operator.
  So a deployment must make the honest operators agree on the leaf index and the message before an operator sends a share.
  `doc/sign.md`, Section 3.1, has an exchange of acknowledgements for this.
- Each bottom key has a commitment `c_e` to its randomizer value.
  Round 2 checks the sum of the round-1 shares against it.
  This check has no published source.
- A corruption gives the keys of an operator and nothing else, and it stops after `t - 1` distinct operators.
  So the claim is for an operator that keeps no other secret state.
  An operator that got its keys from the key generation of `doc/dkg.md` must erase the private state of each phase of it, with its PRSS keys.
- `F` is a sum of hashes, as in the note.
  PRAWNS, Section 5, builds it from a secure PRF.
- The share of an operator has one mask under the common key of each pair, as in the note.
  PRAWNS, Section 5.1, has two masks for each pair.
- The hash input of each term of `F` starts with the tag `thlxmss-prf`, and the hash input of each mask starts with the tag `thlxmss-mask`.
  So a term input differs from a mask input, and both differ from each `Th` input, each commitment input and each input of the scheme seed.
- The adversary gets the public key and the top tree at the start.
  A successful tree request gives a bottom tree with the opened randomizer value of its top key.
  PRAWNS, Figure 3, gives the public key and the key of the combiner at the start.
- A verified forgery that differs from the honest signature also wins.
  This is strong unforgeability, which goes beyond the one-time unforgeability of PRAWNS.

## Operations

| File | Content |
| --- | --- |
| `Types.lean` | The committee, the keys of one operator, the public trees and the requests to the operators |
| `Tprf.lean` | The threshold PRF `F`, the share `eval` of one operator and `combine` |
| `KeyGen.lean` | The trees of the key and `dealerKeyGen`, the key generation of the trusted dealer |
| `Sign.lean` | The answer of the operators to each request, the combination of the shares and the run of an honest quorum |
| `Proofs/Game.lean` | The security game `Tsig.game` and the forgery claim |
| `Proofs/Correctness/Statement.lean` | The honest run `Tsig.honestRun` and the correctness claim |
| `Proofs/Unforgeability.lean`, `Proofs/Correctness.lean` | The two theorems |

## Tests

The tests are in `ThresholdLeanXmssTest/`, outside the default build.
`Bytes/Vectors.lean` compares the byte layouts and the hashes of the model with byte strings that the Rust code printed.
The vectors are for the committee `t = 2`, `n = 3`, the quorum `{0, 2}` and one bottom key.
The other folders hold controls of the claims.
A control is a changed scheme or game that must break a claim, or a witness that an intermediate statement is not empty.

## What is proved

A step of the Lean workflow checks that each declaration of this folder depends only on `propext`, `Classical.choice` and `Quot.sound`.

### `ThresholdLeanXmss.stronglyUnforgeable`

The theorem is in `Proofs/Unforgeability.lean`, and it proves `ThresholdLeanXmssStronglyUnforgeable C` of `Proofs/Game.lean` for each committee `C`.
It is about signing with the trusted dealer `Tsig.dealerKeyGen`.
The dealer builds the full top tree and each requested bottom tree, each tree with all `2^16` keys.

The game `Tsig.game` adapts the generic strong-unforgeability game `SufCma`, with the threshold operators in the place of the signer and with its own win condition.
The adversary gets the public key and the top tree.
It asks the operators for bottom trees, for the two rounds of signing with any quorum, and for the keys of an operator.
The corruption is adaptive, and the operators refuse to release a new operator after `t - 1` distinct ones.
A verified forgery wins when fewer than `t` operators were released at its leaf index for its message.
These are the corrupt operators and the operators that answered round 2 there, over all quorums.
A verified forgery also wins when it differs from the honest signature of the initial state of the dealer for its leaf index and message, also when no such signature exists.

The model is the random-permutation model.
Each hash is Keccak-256 over one uniformly random permutation of the Keccak state, and the adversary asks for the permutation and for its inverse.
The adversary makes classical queries, and it has no bound on its computation.
Take a committee with `n <= 32`.
Let `r <= 2^64` bound the operator requests of the adversary, refusals and repeats included.
Let `q` bound the forward and inverse permutation calls of the adversary itself.
Let `N = C(n, t - 1) + n^2` bound the hidden keys, which are the seeds and the pair keys.
Each budget holds on every path of the adversary, for every public output and every answer.
Then the adversary wins with probability at most

```text
(q + 2^10 + r + ceil(N / 4) + 2) / 2^127
```

The calls of the dealer, of the operators and of the final verification are not in `q`.
The terms after `q` are the slack `securitySlack`.
Each unit of it is one guess of a hidden value that costs the adversary no own call.

| Term | Pays for |
| --- | --- |
| `2^10` | The hash calls of the final verification and the values of the forgery, as in the bound of one signer. The proof needs 318. |
| `r` | One hash call of the reduction for each operator request |
| `ceil(N / 4) + 1` | A hash call of the adversary that hits a hidden key, and two equal hidden keys |
| `1` | The step from the random-oracle model to the random-permutation model |

The slack pays the security loss from these calls, and it does not limit their number.
For comparison, the corollary of EthLib for one signer has a rule of use, at most `2^32` signing requests and the bound `(q + 2^10) / 2^127`.

### `ThresholdLeanXmss.signingCorrectness`

The theorem is in `Proofs/Correctness.lean`, and it proves `SigningCorrectness C` of `Proofs/Correctness/Statement.lean` for each committee `C`.
It has no premise on the committee.
Both parts are about one run of an honest quorum from the initial state of the operators, for each quorum, leaf index and message.

Its first part holds for every fixed hash and every dealer state.
The quorum can return no signature, but its end check, which compares each chain end with the public row, never fails.
Each signature that it returns verifies under the public key.

Its second part is about a run after a fresh key generation of the dealer.
It bounds the probability that the quorum returns no signature by

```text
2 (1 - CODE_SIZE / 2^128)^(2^32)
```

`CODE_SIZE` is the number of codewords of leanXMSS, and the factor `2` counts the search of the top signature and the search of the message.
This bound is in the random-oracle model on bytes, not in the random-permutation model.
It holds from any cache of the oracle that holds no input of the form of a trial input of either search at that leaf index, for each public parameter.
EthLib defines the two cache predicates, `CacheAvoids` in `EthLib/Cryptography/Proofs/QueryAvoidance.lean` with `IsTopTrialQuery` and `IsBottomTrialQuery` in `EthLib/Cryptography/Proofs/Xmss/SignatureFailure.lean`.

## What is not proved

- Both theorems are about the trusted dealer.
  The [DKG library](../ThresholdLeanXmssDkg/README.md) states the key generation with a static coalition, and no theorem gives a numerical bound on a forgery in the system with it.
- The agreement of the honest operators on one message for each leaf index is an assumption.
  The game has it as the lock of the first round-1 request, and a deployment must enforce it.
- No theorem covers the network.
  The model has typed requests from identified operators.
  It assumes synchronous rounds, private authenticated links and an injective encoding of each message.
- No theorem covers an operator that keeps more secret state than its keys.
  Adaptive corruption is proved for the trusted dealer only, and the erasure of the state does not give it for the key generation of `doc/dkg.md`.
- No theorem covers the pruned keys of the Rust code (`--leaves`), which build trees with fewer than `2^16` keys.
- The forgery claim says nothing beyond its caps of 32 operators and `2^64` operator requests.
  The correctness theorem has neither cap.
- No theorem covers another committee than `n = 2t - 1`.
- `signingCorrectness` is about an honest quorum.
  A corrupt operator in a quorum can stop a signature, and no theorem bounds that.
- No theorem states that the Lean model and the Rust crate compute the same values.
  The test vectors check one committee.
- The forgery claim holds in the random-permutation model only, so it says nothing about an attack that uses the structure of the Keccak permutation.
