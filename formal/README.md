# formal

This folder holds the Lean 4 model of threshold leanXMSS signing with a trusted dealer, and the proofs of its two claims.
[ThresholdLeanXmss/README.md](./ThresholdLeanXmss/README.md) explains the scheme and states each theorem with its scope, its sources and what it does not prove.

| Theorem | File | Claim |
| --- | --- | --- |
| `ThresholdLeanXmss.stronglyUnforgeable` | `ThresholdLeanXmss/Proofs/Unforgeability.lean` | For `n <= 32`, an adversary that corrupts at most `t - 1` operators adaptively forges with probability at most `(q + slack) / 2^127` in the random-permutation model, with at most `q` own permutation calls and at most `2^64` operator requests |
| `ThresholdLeanXmss.signingCorrectness` | `ThresholdLeanXmss/Proofs/Correctness.lean` | For every fixed hash, each signature of a run of an honest quorum verifies. In the random-oracle model on bytes, a run after a fresh key generation, from a cache that avoids the trial inputs of its two searches, returns no signature with probability at most `2 (1 - CODE_SIZE / 2^128)^(2^32)` |

## Where things live

| Path | Content |
| --- | --- |
| [ThresholdLeanXmss.lean](./ThresholdLeanXmss.lean), [ThresholdLeanXmss/](./ThresholdLeanXmss/) | The signing scheme with the trusted dealer, Lake library `ThresholdLeanXmss` |
| [ThresholdLeanXmss/Proofs/](./ThresholdLeanXmss/Proofs/) | The game, the two claims and their proofs, Lake library `ThresholdLeanXmssProofs` |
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
