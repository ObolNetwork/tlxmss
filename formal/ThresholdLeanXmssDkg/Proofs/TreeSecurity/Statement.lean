module

public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.Ideal
public import ThresholdLeanXmssDkg.Proofs.Mpc.ByteOracle.Hop

/-!
# The security claim of tree generation

The ceremonies of the tree generation against the dealer of each tree, on the byte oracle, as the
ideal process of Goldwasser and Lindell in game form.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)

variable {C : Committee} {E : Type}
variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (circuits : RowCircuits)
  (settings : Settings) (ceremonies : ℕ)

variable [SampleableType E]

/-- **The security of tree generation** compares the real ceremonies with the dealer of each tree.

Take a coalition `D` of at most `t - 1` of the `n = 2t - 1` operators, fixed before the seed
generation for the life of the keys. An adversary `A` plays `D` on the network. It starts at most
`ceremonies` ceremonies, each for any tree and in a new session, so an attempt is one more ceremony.
It also asks an oracle `X`, which reads the seeds and the pair keys only by key calls, for each
other use of the keys. Then it gives a guess. In the real game each ceremony is the real tree
generation. In the ideal game the dealer draws a fresh seed for each term that `D` lacks and a fresh
pair key for each pair of two honest operators. Each ceremony then gives the simulator only the tree
of the dealer, and each honest operator that keeps an output keeps that tree. Both games run the
real seed generation and each vote. The two games accept with probabilities that differ by at most

`ceremonyIdealError q + keyHitError q + idealKeyHitError q + streamAdv(real) + streamAdv(ideal)`

* The property is the ideal process with unanimous abort and no fairness of Goldwasser and Lindell,
  Definitions 3 and 7, with the simulator of Goyal and Song, Theorem 2, in game form. The oracle
  `X` stands for the environment (Canetti 2000, Section 5).
* The model is the byte oracle of EthLib. It has the table of the fixed function `Th` on the MPC
  inputs and on the commitments of the top keys (`baseCache Th`), and it is lazy on each other
  input. The rounds are synchronous, the adversary is rushing and reads only the messages to `D`,
  and each vote is on an assumed broadcast channel.
* `CeremonyHashBounded` takes one bound for the start, for each round, for `main` and for each
  answer of `X`, over every path and every input. Their worst-case sum is at most `q`. The hash
  calls of the honest operators are free.
* `ceremonyIdealError` is the fixed error of the emulation of the runs and of the seeds, and of a
  wrong output or a split after a vote. Its copy-hash term `ceremonyCopyError` is quadratic in the
  charged hash calls. `keyHitError` and `idealKeyHitError` are the hash terms of the hidden keys.
  Each stream advantage is the PRF advantage of `prgReduction` on its game against
  `hiddenStreams aes`, with one key for each stream. No theorem bounds it.
* The circuits compute the rows of the tree with `Th` (`RowCircuitsCompute`), because the dealer
  builds its tree on the same oracle, which is `Th` on the MPC inputs. Each circuit has an output,
  at most `2^32` layers, and at most `2^32` gates and outputs together (`RowCircuitsBounded`), so
  each program is well formed and its round labels fit one session.
  These two are duties of the caller who chooses the circuits.
* At most 32 operators is the range of the step of the proof on the byte oracle. A positive batch
  size makes the batches cover each row before the public step computes the root. -/
def DkgTreeSecurity : Prop :=
  RowCircuitsCompute circuits (fixedHash C Th) → RowCircuitsBounded circuits →
    C.n ≤ 32 → 0 < settings.batchSize →
      ∀ (D : Coalition C) (X : TreeGeneration.KeyedAux HashSpec C)
        (A : CeremonyAdversary HashSpec C E (X.toAux (romHash C aes).toHash)) (q : ℕ),
        CeremonyHashBounded circuits settings ceremonies A q →
          |accepts (baseCache Th) (ceremonyGame (romHash C aes) K circuits settings D ceremonies A) -
              accepts (baseCache Th)
                (idealCeremonyGame (romHash C aes) K circuits settings D ceremonies A)| ≤
            ceremonyIdealError C E circuits settings ceremonies q + keyHitError C q +
              idealKeyHitError C q +
              streamAdvantage aes (romHash C aes) (baseCache Th) D
                (fun h => ceremonyGame h K circuits settings D ceremonies A.liftStreams) +
              streamAdvantage aes (romHash C aes) (baseCache Th) D
                (fun h => idealCeremonyGame h K circuits settings D ceremonies A.liftStreams)

end ThresholdLeanXmss.Dkg
