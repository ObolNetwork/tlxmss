# formal

This folder holds the Lean 4 models of threshold leanXMSS signing with a trusted dealer and key generation without a dealer.
[ThresholdLeanXmss/README.md](./ThresholdLeanXmss/README.md) explains the scheme and states each theorem with its scope, its sources and what it does not prove.

| Theorem | File | Claim |
| --- | --- | --- |
| `ThresholdLeanXmss.stronglyUnforgeable` | `ThresholdLeanXmss/Proofs/Unforgeability.lean` | For `n <= 32`, an adversary that corrupts at most `t - 1` operators adaptively forges with probability at most `(q + slack) / 2^127` in the random-permutation model, with at most `q` own permutation calls and at most `2^64` operator requests |
| `ThresholdLeanXmss.signingCorrectness` | `ThresholdLeanXmss/Proofs/Correctness.lean` | For every fixed hash, each signature of a run of an honest quorum verifies. In the random-oracle model on bytes, a run after a fresh key generation, from a cache that avoids the trial inputs of its two searches, returns no signature with probability at most `2 (1 - CODE_SIZE / 2^128)^(2^32)` |
| `ThresholdLeanXmss.Dkg.dkgTreeSecurity` | `ThresholdLeanXmssDkg/Proofs/TreeSecurity/Theorem.lean` | For `n = 2t - 1 <= 32`, a static coalition of at most `t - 1` operators and a hash-bounded adversary, the real ceremonies and the dealer of each tree accept with probabilities within a fixed error, two hash terms and two stream advantages, on the byte oracle with the table of a fixed `Th` |
| `ThresholdLeanXmss.Dkg.dkgCorrectness` | `ThresholdLeanXmssDkg/Proofs/Correctness/Theorem.lean` | In the same model with a hash-bounded adversary, each honest output of a ceremony is the tree of the dealer and no vote splits, except with probability at most a fixed error, a hash term and a stream advantage |
| `ThresholdLeanXmss.Dkg.dkgCompleteness` | `ThresholdLeanXmssDkg/Proofs/Completeness/Theorem.lean` | In the same model with no corrupt operator, one ceremony leaves an operator without its keys or the tree with probability at most two fixed terms and a stream advantage, and each test of its outputs is within the same two terms and its own stream advantage of the test on the outputs of the dealer |
| `ThresholdLeanXmss.Dkg.dkgSecurityPreservation` | `ThresholdLeanXmssDkg/Proofs/SecurityPreservation/Theorem.lean` | In the same model with `2 <= n`, a hash-bounded forger against the system with the DKG wins at most as often as the named forger `dkgReduction` against the trusted dealer, plus a fixed error, a stream advantage and a binding term with no bound |

[ThresholdLeanXmssDkg/README.md](./ThresholdLeanXmssDkg/README.md) gives the bounds and the limits of the four DKG theorems.

## Where things live

| Path | Content |
| --- | --- |
| [ThresholdLeanXmss.lean](./ThresholdLeanXmss.lean), [ThresholdLeanXmss/](./ThresholdLeanXmss/) | The signing scheme with the trusted dealer, Lake library `ThresholdLeanXmss` |
| [ThresholdLeanXmss/Proofs/](./ThresholdLeanXmss/Proofs/) | The game, the two claims and their proofs, Lake library `ThresholdLeanXmssProofs` |
| [ThresholdLeanXmssDkg/](./ThresholdLeanXmssDkg/) | The setup protocol and MPC executor, Lake library `ThresholdLeanXmssDkg` |
| [ThresholdLeanXmssDkg/Proofs/](./ThresholdLeanXmssDkg/Proofs/) | The four DKG claims and their proofs, Lake library `ThresholdLeanXmssDkgProofs` |
| [ThresholdLeanXmssDkg/Proofs/Mpc/](./ThresholdLeanXmssDkg/Proofs/Mpc/) | Instruction contracts, emulation and the generic ceremony games |
| [ThresholdLeanXmssTest/](./ThresholdLeanXmssTest/) | The controls of the claims and the test vectors from the Rust code, Lake library `ThresholdLeanXmssTest` |

The library code imports no proof, so a proof cannot change a definition.
No library imports the tests.

## Build

```sh
cd formal
lake build                        # the scheme and the proofs
lake build ThresholdLeanXmssTest  # the controls and the test vectors
```

The Lean workflow runs both builds and three checks.
`.github/scripts/check_imports.py` checks the two import rules above.
`.github/scripts/escape_scan.py` reads the source of each file for a `sorry`, an `axiom`, a `native_decide` or a way to skip the kernel.
`.github/scripts/check_axioms.sh` checks that each declaration depends only on `propext`, `Classical.choice` and `Quot.sound`, through each dependency.
