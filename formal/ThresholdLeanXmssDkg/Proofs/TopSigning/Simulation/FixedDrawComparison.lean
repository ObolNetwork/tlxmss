module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Simulation.FlagBody
public import ThresholdLeanXmssDkg.Proofs.TopSigning.Simulation.HybridTreeFailure

/-!
# Parts and row comparisons at fixed dealer draws

Comparing the named bodies for each draw of the parameter and private keys gives the comparisons
of the complete games.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

variable {C : Committee}

/-- With bad private values each flag of a flag game on the merged keys has a key collision, so
its hit flag holds. -/
private theorem callFlags_hit_of_not_topGood (D : Coalition C) {w v : SeedPriv C} (h : ¬ TopGood D w v)
    (publicParam : BitVec 128) (y : Tsig.TopTree × Bool × List (unifSpec + HashSpec).Domain × Bool) :
    (callFlags D ⟨Tsig.lanes2 publicParam, (mergePriv D w v).term, (mergePriv D w v).pair, y.1⟩ y.2).2.1 =
      true := by
  have hc : KeyCollision (C := C)
      ⟨Tsig.lanes2 publicParam, (mergePriv D w v).term, (mergePriv D w v).pair, y.1⟩ :=
    by_contra fun hk => h (topGood_of_not_keyCollision (Tsig.lanes2 publicParam) y.1 hk)
  simp [callFlags, hc]

variable (D : Coalition C) (Th : HashInput → HashOutput)

/-- **The named parts bound** compares the real forgery probability with a win or hit under
simulated parts for valid placeholders and good private values within the quorum encoding limit.
-/
def TopPartsNamedStep : Prop :=
  C.n ≤ 32 → ∀ (B : TopForger HashSpec C) (publicParam : BitVec 128) (w v : SeedPriv C)
    (u : {n : KeyName C // Hidden D n} → Seed), TopPlaceholders D w u → TopGood D w v →
    Pr{let z ← (simulateQ (deriveRealImpl (topEnc D v)) (simulateQ deriveOverImpl
        (forgeryBodyOver (namedOver D u) D forgerOver B publicParam
          (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair))).run'
        (baseCache Th)}[z = true] ≤
      Pr{let y ← (simulateQ (deriveRealImpl (topEnc D v)) (simulateQ deriveOverImpl
          (partsCallBodyOver (namedOver D u) D forgerOver B publicParam
            (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair))).run'
          (baseCache Th)}[winOrHit (callFlags D ⟨Tsig.lanes2 publicParam, (mergePriv D w v).term,
            (mergePriv D w v).pair, y.1⟩ y.2) = true]

/-- **The named row law** equates flag probabilities before and after replacing dealer rows for
valid placeholders and good private values. -/
def TopRowsNamedStep : Prop :=
  ∀ (B : TopForger HashSpec C) (publicParam : BitVec 128) (w v : SeedPriv C)
    (u : {n : KeyName C // Hidden D n} → Seed), TopPlaceholders D w u → TopGood D w v →
    Pr{let y ← (simulateQ (deriveRealImpl (topEnc D v)) (simulateQ deriveOverImpl
        (searchCallBodyOver (namedOver D u) D forgerOver B publicParam
          (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair))).run'
        (baseCache Th)}[anyFlag (callFlags D ⟨Tsig.lanes2 publicParam, (mergePriv D w v).term,
          (mergePriv D w v).pair, y.1⟩ y.2) = true] =
      Pr{let y ← (simulateQ (deriveRealImpl (topEnc D v)) (simulateQ deriveOverImpl
          (rowsCallBodyOver (namedOver D u) D forgerOver B false publicParam
            (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair))).run'
          (baseCache Th)}[anyFlag (callFlags D ⟨Tsig.lanes2 publicParam, (mergePriv D w v).term,
            (mergePriv D w v).pair, y.1⟩ y.2) = true]

/-- Averaging the parts comparison over dealer draws bounds the real forgery probability within
the quorum encoding limit. -/
theorem topPartsHopSmall_of_namedStep (h : ∀ D : Coalition C, TopPartsNamedStep D Th) :
    TopPartsHopSmall (C := C) Th := by
  intro hn D B
  rw [← id_map (topForgeryGame (Tsig.romHash C) D B), accepts_map_eq, accepts_map_eq]
  refine ENNReal.toReal_mono (prEvent_ne_top _) ?_
  rw [prEvent_topForgeryGame_named D hn B (baseCache Th) (fun z => id z = true),
    prEvent_partsFlagGame_named D hn B (baseCache Th) (fun z => winOrHit z = true)]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun publicParam => ?_
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun w => ?_
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun v => ?_
  rw [prEvent_map]
  by_cases hg : TopGood D w v
  · exact h D hn B publicParam w v _ (Classical.choose_spec (exists_topPlaceholders D hn w)) hg
  · refine (prEvent_mono _ _ (fun _ => True) fun _ _ => trivial).trans ?_
    rw [prEvent_true_eq_one]
    refine le_of_eq (prEvent_eq_one_of_forall_mem_support _ _ fun y _ => ?_).symm
    simp only [winOrHit, callFlags_hit_of_not_topGood D hg publicParam y, Bool.or_true]

/-- Averaging the row comparison over dealer draws gives the same flag probabilities within the
quorum encoding limit. -/
theorem topRowsHop_of_namedStep (hn : C.n ≤ 32) (h : ∀ D : Coalition C, TopRowsNamedStep D Th) :
    TopRowsHop (C := C) Th := by
  intro D B
  rw [accepts_map_eq, accepts_map_eq]
  refine congrArg ENNReal.toReal ?_
  rw [prEvent_searchFlagGame_named D hn B (baseCache Th) (fun z => anyFlag z = true),
    prEvent_rowsFlagGame_named D hn B false (baseCache Th) (fun z => anyFlag z = true)]
  have hstep : ∀ publicParam w v,
      Pr{let y ← (fun y => callFlags D ⟨Tsig.lanes2 publicParam, (mergePriv D w v).term,
          (mergePriv D w v).pair, y.1⟩ y.2) <$>
        (simulateQ (deriveRealImpl (topEnc D v)) (simulateQ deriveOverImpl
          (searchCallBodyOver (namedOver D (Classical.choose (exists_topPlaceholders D hn w))) D
            forgerOver B publicParam
            (mergePriv D w (placePriv D (Classical.choose (exists_topPlaceholders D hn w)))).term
            (mergePriv D w (placePriv D (Classical.choose (exists_topPlaceholders D hn w)))).pair))).run'
          (baseCache Th)}[anyFlag y = true] =
      Pr{let y ← (fun y => callFlags D ⟨Tsig.lanes2 publicParam, (mergePriv D w v).term,
          (mergePriv D w v).pair, y.1⟩ y.2) <$>
        (simulateQ (deriveRealImpl (topEnc D v)) (simulateQ deriveOverImpl
          (rowsCallBodyOver (namedOver D (Classical.choose (exists_topPlaceholders D hn w))) D
            forgerOver B false publicParam
            (mergePriv D w (placePriv D (Classical.choose (exists_topPlaceholders D hn w)))).term
            (mergePriv D w (placePriv D (Classical.choose (exists_topPlaceholders D hn w)))).pair))).run'
          (baseCache Th)}[anyFlag y = true] := by
    intro publicParam w v
    rw [prEvent_map, prEvent_map]
    by_cases hg : TopGood D w v
    · exact h D B publicParam w v _ (Classical.choose_spec (exists_topPlaceholders D hn w)) hg
    · rw [prEvent_eq_one_of_forall_mem_support _ _ fun y _ => ?_,
        prEvent_eq_one_of_forall_mem_support _ _ fun y _ => ?_]
      · simp only [anyFlag, callFlags_hit_of_not_topGood D hg publicParam y,
          Bool.or_true, Bool.true_or]
      · simp only [anyFlag, callFlags_hit_of_not_topGood D hg publicParam y,
          Bool.or_true, Bool.true_or]
  refine le_antisymm ?_ ?_
  · refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun publicParam => ?_
    refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun w => ?_
    refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun v => ?_
    exact (hstep publicParam w v).le
  · refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun publicParam => ?_
    refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun w => ?_
    refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun v => ?_
    exact (hstep publicParam w v).ge

end ThresholdLeanXmss.Dkg.TreeGeneration
