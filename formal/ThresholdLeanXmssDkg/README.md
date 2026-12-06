# Threshold leanXMSS key generation

The signing library [ThresholdLeanXmss](../ThresholdLeanXmss/README.md) assumes a trusted dealer.
This library replaces the dealer by a setup among the `n` operators.
The seed generation, a setup with commit, reveal and echo, gives each operator the public parameter, its seeds and its pair keys.
Then one MPC program, the tree generation, makes the top tree and each bottom tree from these keys.
A ceremony is one run of the tree generation in a new session, and an attempt is one more ceremony for the same tree.
The seed generation and each ceremony end with one vote on an assumed broadcast channel, which makes the abort unanimous.
In the model, a signing oracle gives the top signature of the root of a bottom tree and the rounds of top sessions, outside the ceremony.
The protocol follows Goyal and Song ([ePrint 2020/134](https://eprint.iacr.org/2020/134)), and [`doc/dkg.md`](../../doc/dkg.md) describes the protocol of the Rust code.

## Layout

| Path | Content |
| --- | --- |
| `Hash.lean`, `Layouts.lean`, `Network.lean`, `Setup.lean`, `Vote.lean` | The hash calls and their bytes, the synchronous rounds, the seed generation and the vote |
| `Circuit.lean`, `Trees.lean`, `Run.lean`, `Check.lean`, `BuildingBlocks.lean` | The row circuits, the jobs of the trees, the MPC building blocks and the check |
| `Mpc/Program.lean` | The instruction set, the symbolic state and the executor |
| `Proofs/Mpc/` | The relation of two runs, the contract of each instruction, the generic games and claims |
| `Proofs/TreeGeneration/`, `Proofs/SeedGeneration/`, `Proofs/Dealer/`, `Proofs/IdealProcess/` | The tree generation as an MPC program, the seed generation, the dealer and the ideal process |
| `Proofs/Signing/`, `Proofs/TopSigning/`, `Proofs/ReductionBudget/` | The forgery game with the DKG, the top sessions and the cost of `dkgReduction` |
| `Proofs/<Claim>/Statement.lean`, `Proofs/<Claim>/Theorem.lean` | The statement and the theorem of each claim |
| `../ThresholdLeanXmssTest/Dkg/` | Witnesses of the circuit and budget hypotheses at 16-of-31 with the zero table, constants and hash counts at one operator, and a forger with no oracle call |

## What is proved

The four theorems are in the namespace `ThresholdLeanXmss.Dkg`.
Each statement docstring gives each hypothesis on the circuits, the committee, the batch size and the budget, with its reason.
The constants `K : Constants C E` and the instances on the field `E` are parameters.
All four are on the byte oracle of EthLib, with the table of a fixed function `Th` on the MPC inputs and on the commitments of the top keys, and lazy on each other input.
The committee has `n = 2t - 1` operators, and the coalition has at most `t - 1` of them, fixed before the seed generation for the life of the keys.
Each theorem assumes `n <= 32`, so `t <= 16`, a positive batch size, and row circuits that compute the rows with `Th` and are bounded.
The stream advantage of a game is the PRF advantage of `prgReduction` on it against `hiddenStreams aes`, with one key for each stream, where `aes` is a parameter.

- `dkgTreeSecurity` compares the real ceremonies with an ideal game, for at most `ceremonies` ceremonies of any trees, attempts included.
  In the ideal game, the dealer replaces the hidden keys one time after the real seed generation, and each ceremony gives the simulator only the tree of the dealer.
  An oracle `X` reads the keys for each other use of them.
  The acceptance of the two games differs by at most `ceremonyIdealError + keyHitError + idealKeyHitError` plus two stream advantages, if the bounds of `CeremonyHashBounded` sum to at most `q`.
- `dkgCorrectness` bounds the probability that an honest output is not the tree of the dealer, that the seeds are inconsistent, or that a vote splits.
  The bound is `ceremonyCorrectnessError + keyHitError` plus one stream advantage, with the budget of `dkgTreeSecurity`.
- `dkgCompleteness` compares the honest seed generation and one honest ceremony of a tree with fresh outputs of the dealer.
  Some operator lacks its keys or the tree with probability at most `ceremonyAbortError + prssRandHashError C 0` plus one stream advantage.
  For each Boolean test of the outputs, the honest outputs and the outputs of the dealer pass it with probabilities within the same two terms plus the stream advantage of that test.
- `dkgSecurityPreservation` also assumes `n >= 2`, so `t >= 2`.
  Take a forger whose bounds of `DkgForgerHashBounded` sum to at most `q`, with at most `r` requests and `s` top requests.
  It wins with probability at most the win of the named forger `dkgReduction` against the trusted dealer, plus `dkgPreservationError`, one stream advantage and the binding term of `topBindingGame`.
  `dkgReduction` makes at most `q + dkgOverhead + s * topRequestCalls` hash calls and `r + dkgRequestOverhead` requests.

The properties come from the papers.
The tree claims are the ideal process with unanimous abort of Goldwasser and Lindell ([ePrint 2002/040](https://eprint.iacr.org/2002/040), Definitions 3 and 7), with the simulator of Goyal and Song, Theorem 2, in game form.
`dkgSecurityPreservation` adapts Definition 8 of Gurkan and others ([ePrint 2021/005](https://eprint.iacr.org/2021/005)) to threshold signing with top sessions and a static coalition.
Its docstring names each adaptation.

At 16-of-31, `topRequestCalls` is about `2^34`.
The type of `Constants.encode` gives a field of `2^128` elements, and with `RowCircuitsBounded` the formula `Instr.emulationError` gives each check an error below `2^-120`.
Choose `q <= 2^80`, `r + s <= 2^50`, at most `2^17` ceremonies and a batch size of at least 128, so at most 30,208 batches in each ceremony.
Then `dkgPreservationError` is below `2^-80`.

## The generic framework

A program of the MPC is a list of instructions (`Mpc/Program.lean`), and one executor runs it in a real run or in an emulated run.
The emulated run has the same instructions on the keys of the emulation, and at `open` it moves the term that the coalition lacks by the shift of the batch.
This is the simulator of the output phase of Goyal and Song, Theorem 2.
The contract of each instruction (`Proofs/Mpc/Contracts.lean`) says that the real run and the emulated run keep the relation of the two runs, with an error.
The generic theorem `Frame.emulates_of_contracts` gives the claim for each list that the symbolic state allows and whose instructions are admissible (`Instr.Admissible`), with the sum of the errors.
The tree generation is one value `treeGenProgram` of this type, so each theorem applies a generic claim to it.

| Instruction | Protocol step | Error of its contract |
| --- | --- | --- |
| `input` | The sharing of the PRF values of a block, a `Rand` with chosen input (CDI05) | `0` |
| `and` | One AND layer by `F_mult` (Goyal and Song, Protocol 19, step 2) | `0` |
| `out` | The output sharing of the selected circuits | `0` |
| `rerand` | `Rerand` of the output sharing (BBY23, Section 4.3) | `0` |
| `check` | `F_multVerify` (Goyal and Song, Functionality 16 and Protocol 17), with a comparison of the weighted views (as CGH+18, Protocol 3.3) before the verification (in the order of BGIN20, Section 4.2) | A wrong tuple that passes, and two views with one value under the weights |
| `open` | `OpenRep` of the output sharing (MPClan, App. B) | `0` |
| `public` | A public step with calls of `H` and no coin | `0` |

## What is not proved

- The coalition is static, as Goyal and Song prove.
  No theorem covers adaptive corruption of the system with the DKG.
- The rounds are synchronous, the channels are private, the adversary is rushing, and each vote uses an assumed broadcast channel.
- The ceremonies run one after another, and the coalition can make each vote abort.
- The oracle `X` reaches the secret keys only by the PRF calls and the mask calls of `KeyedAux`.
- The signing oracle stores one bottom root for each top key, and its top rounds are not in the release count of the forgery test.
- No theorem shows that a top session on the network completes.
- `dkgSecurityPreservation` gives a relative bound, and no theorem gives a number for a forgery in the world with the fixed `Th`.
  Such a number needs the random-oracle heuristic.
  No theorem states that the system with the DKG is unforgeable.
- The binding term of `dkgSecurityPreservation` has no bound, because the commitments are in the table of `Th`.
- No theorem bounds a stream advantage, and an AES-128 bound for it is outside the theorems.
- The claims hold for `t <= 16`, and `dkgSecurityPreservation` for `t >= 2`.
- The copy-hash term `ceremonyCopyError` is quadratic in the count of the ceremonies.
- No theorem states the number `2^-80`.
- No test in Lean runs a bad protocol against a claim.
- No theorem shows that the row circuits of the Rust code compute the rows.
- No theorem states that the Lean model and the Rust code compute the same values.
