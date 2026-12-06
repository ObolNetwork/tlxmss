module

public import ThresholdLeanXmssDkg.Proofs.Dealer.DeliveredUpToJoint
public import ThresholdLeanXmssDkg.Proofs.TopSigning.Rounds.Joint

/-!
# Joint acceptance at the top-session reduction

The union bound covers an accepted forgery or a failed bottom tree of the same dealer.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.SufCma (runIn)

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E : Type}

section Trees

variable (D : Coalition C)

/-- The forgery game with top sessions after `KeyGen`. -/
def topForgeryRest (B : TopForger HashSpec C) (x : Tsig.PublicOutput × Tsig.SignerState C) :
    OracleComp (unifSpec + HashSpec) Bool := do
  let (out, st) := x
  let (top, _) ← (·, ()) <$> dealerTree (Tsig.romHash C) st.dealer.publicParam st.dealer.seeds .top
  let topOperators : QueryImpl (TopSessionSpec C) (GameM HashSpec C) := fun request =>
    StateT.mk fun st => liftM (topAnswer (Tsig.romHash C) D top st request)
  let run : GameM HashSpec C Tsig.Forgery := do
    let coalition ← corruptCoalition (Tsig.romHash C) D
    simulateQ (QueryImpl.ofLift (unifSpec + HashSpec) (GameM HashSpec C) +
        (staticOperators (Tsig.romHash C) + topOperators))
      (B.main ⟨out.publicKey, top, coalition⟩)
  let ((forgery, _), log) ← (run.run st).run
  Tsig.checkForgery (Tsig.scheme C (Tsig.romHash C)) out st (forgery, log)

private theorem topForgeryGame_eq (B : TopForger HashSpec C) :
    topForgeryGame (Tsig.romHash C) D B =
      (Tsig.scheme C (Tsig.romHash C)).keyGen >>= topForgeryRest D B := by
  unfold topForgeryGame topGameWith topForgeryRest
  rfl

/-- **The forgery game with top sessions and the failure of the bottom trees**. `KeyGen`, the
loop of the opened values and the bottom trees of the dealer (`spareStep`), then the
forgery game with top sessions. It gives `true` when the forgery passes the check or when a
bottom tree of the dealer is `none`. -/
def topForgeryTreesGame (B : TopForger HashSpec C) : OracleComp (unifSpec + HashSpec) Bool := do
  let x ← (Tsig.scheme C (Tsig.romHash C)).keyGen
  let pairs ← ofFnInOrder (2 ^ LAYER_HEIGHT) (spareStep (Tsig.romHash C) x.2.dealer)
  let accept ← topForgeryRest D B x
  pure (accept || (List.finRange (2 ^ LAYER_HEIGHT)).any fun b => pairs[b].2.isNone)

/-- The joint event costs at most top-session forgery acceptance plus one search failure bound
for each bottom tree. -/
private theorem accepts_topForgeryTreesGame_le (Th : HashInput → HashOutput) (B : TopForger HashSpec C) :
    accepts (baseCache Th) (topForgeryTreesGame D B) ≤
      accepts (baseCache Th) (topForgeryGame (Tsig.romHash C) D B) +
        2 ^ LAYER_HEIGHT * searchFailure := by
  set pre : OracleComp (unifSpec + HashSpec)
      ((Tsig.PublicOutput × Tsig.SignerState C) ×
        Vector (Digest × Option Tsig.BottomTree) (2 ^ LAYER_HEIGHT)) :=
    (Tsig.scheme C (Tsig.romHash C)).keyGen >>= fun x =>
      ofFnInOrder (2 ^ LAYER_HEIGHT) (spareStep (Tsig.romHash C) x.2.dealer) >>= fun pairs =>
        pure (x, pairs) with hpre
  have split : topForgeryTreesGame D B = pre >>= fun p => topForgeryRest D B p.1 >>= fun accept =>
      pure (accept || (List.finRange (2 ^ LAYER_HEIGHT)).any fun b => p.2[b].2.isNone) := by
    simp only [topForgeryTreesGame, hpre, bind_assoc, pure_bind]
  have hle := accepts_bind_le_add_of_eq (baseCache Th) pre
    (fun p => topForgeryRest D B p.1 >>= fun accept =>
      pure (accept || (List.finRange (2 ^ LAYER_HEIGHT)).any fun b => p.2[b].2.isNone))
    (fun p => topForgeryRest D B p.1)
    (fun p => ∃ b : Fin (2 ^ LAYER_HEIGHT), p.2[b].2 = none) fun p hp => by
      have hany : ((List.finRange (2 ^ LAYER_HEIGHT)).any fun b => p.2[b].2.isNone) = false := by
        rw [List.any_eq_false]
        intro b _ hb
        exact hp ⟨b, by simpa [Option.isNone_iff_eq_none] using hb⟩
      simp only [hany, Bool.or_false, bind_pure]
  -- The loop is a read with no use before the forgery game.
  have hacc : accepts (baseCache Th) (pre >>= fun p => topForgeryRest D B p.1) =
      accepts (baseCache Th) (topForgeryGame (Tsig.romHash C) D B) := by
    rw [topForgeryGame_eq, hpre]
    simp only [bind_assoc, pure_bind]
    unfold accepts
    rw [runIn_eq_law (C := C) Th, runIn_eq_law (C := C) Th]
    unfold Dkg.liftStreams
    simp only [simulateQ_bind]
    exact congrArg ENNReal.toReal
      (prEvent_law_bind_congr' _ _ _ _ _ fun x w' => prEvent_law_drop_all _ _ _ w')
  -- The coins of the top tree in `sparePrefix` are draws with no use before the loop.
  have hbad : Pr{let p ← runIn (lazyFrom (baseCache Th)) pre}[∃ b : Fin (2 ^ LAYER_HEIGHT),
      p.2[b].2 = none] =
      Pr{let z ← runIn (lazyFrom (baseCache Th)) (sparePrefix (Tsig.romHash C))}[SpareBad z] := by
    have m1 : Pr{let p ← runIn (lazyFrom (baseCache Th)) pre}[∃ b : Fin (2 ^ LAYER_HEIGHT),
        p.2[b].2 = none] =
        Pr{let v ← runIn (lazyFrom (baseCache Th)) ((fun p => p.2) <$> pre)}[∃ b : Fin (2 ^ LAYER_HEIGHT),
          v[b].2 = none] := by
      rw [runIn_lazyFrom_map, prEvent_map]
    have m2 : Pr{let z ← runIn (lazyFrom (baseCache Th)) (sparePrefix (Tsig.romHash C))}[SpareBad z] =
        Pr{let v ← runIn (lazyFrom (baseCache Th)) ((fun z => z.2.2.2.2) <$> sparePrefix (Tsig.romHash C))}[
          ∃ b : Fin (2 ^ LAYER_HEIGHT), v[b].2 = none] := by
      rw [runIn_lazyFrom_map, prEvent_map]
      rfl
    rw [m1, m2, runIn_eq_law (C := C) Th, runIn_eq_law (C := C) Th, hpre]
    simp only [sparePrefix, map_bind, map_pure]
    unfold Dkg.liftStreams
    simp only [simulateQ_bind]
    refine prEvent_law_bind_congr' _ _ _ _ _ fun x w' => ?_
    rw [prEvent_law_drop_all, prEvent_law_drop_all, prEvent_law_drop_all]
  have hfail : (Pr{let z ← runIn (lazyFrom (baseCache Th)) (sparePrefix (Tsig.romHash C))}[SpareBad z]).toReal ≤
      2 ^ LAYER_HEIGHT * searchFailure := by
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) searchFailure_ne_top)
      (topTreesFailRarely (C := C) Th)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat, searchFailure_toReal] at h
  rw [split]
  rw [hacc, hbad] at hle
  linarith

end Trees

section Compose

variable (aes : Aes) [Field E] [Algebra Bit E] (K : Constants C E) (circuits : RowCircuits)
  (settings : Settings) (ceremonies : ℕ) (Th : HashInput → HashOutput)

/-- **Joint comparison with top sessions**. For a forger within its hash budget, the joint
acceptance probability exceeds the corresponding probability at `dkgReductionTop` by at
most `seedCouplingError`. -/
def DealtJointIsTopTrees : Prop :=
  ∀ (D : Coalition C) (A : DkgForger HashSpec C E) (q : ℕ),
    DkgForgerHashBounded circuits settings ceremonies A q →
      accepts (baseCache Th) (dealtJointGame aes K circuits settings ceremonies D A) ≤
        accepts (baseCache Th) (topForgeryTreesGame D
            (dkgReductionTop D K circuits settings ceremonies aes A)) +
          seedCouplingError C q

/-- The joint comparison and the bound for failed bottom trees imply `DealtJointIsTop`. -/
private theorem dealtJointIsTop_of_trees
    (coupling : DealtJointIsTopTrees aes K circuits settings ceremonies Th) :
    DealtJointIsTop aes K circuits settings ceremonies Th := by
  intro D A q hq
  have h1 := coupling D A q hq
  have h2 := accepts_topForgeryTreesGame_le D Th (dkgReductionTop D K circuits settings ceremonies aes A)
  linarith

/-- The joint comparison with top sessions implies `IdealSeedFreeForgeryIsTop`. -/
theorem idealSeedFreeForgeryIsTop_of_topTrees
    (coupling : DealtJointIsTopTrees aes K circuits settings ceremonies Th) :
    IdealSeedFreeForgeryIsTop aes Th K circuits settings ceremonies :=
  idealSeedFreeForgeryIsTop_of_joint aes K circuits settings ceremonies Th
    (dealtJointIsTop_of_trees aes K circuits settings ceremonies Th coupling)

end Compose

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing
