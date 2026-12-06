module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Shares.Lift

/-!
# The law of real and simulated signing parts

PRAWNS Theorem 5.1, Game 2, simulates the honest parts. Equality of the win and log laws gives
the ideal parts bound.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration.TopParts

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} (D : Coalition C) (Th : HashInput → HashOutput)

/-- **The real parts and the simulated parts have one law.** Within the quorum encoding limit,
in the ideal world from the start state, the flag body with the real parts of `Eval'` and the
flag body with the pads and the sum of the simulator give one law of the win and of the log
(PRAWNS, proof of Theorem 5.1, Game 2). -/
def RealPartsLaw : Prop :=
  C.n ≤ 32 → ∀ (B : TopForger HashSpec C) (publicParam : BitVec 128) (w v : SeedPriv C)
    (u : {n : KeyName C // Hidden D n} → Seed), TopPlaceholders D w u → TopGood D w v →
    (fun z => (z.1.2.1, z.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w))
        (simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl
          (realCallBody (namedOver D u) D forgerOver B publicParam
            (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair)))).run
        ⟨baseCache Th, ∅, []⟩ =ᵈ
      (fun z => (z.1.2.1, z.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w))
        (simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl
          (partsCallBodyOver (namedOver D u) D forgerOver B publicParam
            (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair)))).run
        ⟨baseCache Th, ∅, []⟩

variable {D Th}

/-- The win or the bad event of the forgery body has the mass of the win or the bad event of the
flag body with the real parts. -/
private theorem prEvent_forgeryBodyOver_eq_realCallBody (hn : C.n ≤ 32) (B : TopForger HashSpec C)
    (publicParam : BitVec 128) {w v : SeedPriv C} {u : {n : KeyName C // Hidden D n} → Seed}
    (hu : TopPlaceholders D w u) :
    Pr{let z ← (simulateQ (deriveIdealImpl (topDset D w))
        (simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl
          (forgeryBodyOver (namedOver D u) D forgerOver B publicParam
            (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair)))).run
        ⟨baseCache Th, ∅, []⟩}[z.1 = true ∨
          DeriveBad (fun x : {x : TopX C D // TopMatched D x} => topEnc D v x.1) z.2] =
      Pr{let z ← (simulateQ (deriveIdealImpl (topDset D w))
          (simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl
            (realCallBody (namedOver D u) D forgerOver B publicParam
              (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair)))).run
          ⟨baseCache Th, ∅, []⟩}[z.1.2.1 = true ∨
          DeriveBad (fun x : {x : TopX C D // TopMatched D x} => topEnc D v x.1) z.2] := by
  have h := forgeryBodyOver_lawEq_realCallBody (enc := topEnc D v) hn hu B publicParam _ pure
    ⟨baseCache Th, ∅, []⟩ trivial
  simp only [bind_pure, world, simulateQ_map, StateT.run_map, Functor.map_map] at h
  have h' := h.prEvent_eq fun p => p.1 = true ∨
    ∃ t ∈ p.2, ∃ x : {x : TopX C D // TopMatched D x}, topEnc D v x.1 = t
  rw [prEvent_map, prEvent_map] at h'
  exact h'

/-- **`TopPartsIdealLaw` from the law of the real and the simulated parts.** -/
private theorem topPartsIdealLaw_of_realPartsLaw (h : RealPartsLaw D Th) : TopPartsIdealLaw D Th := by
  intro hn B publicParam w v u hu hg
  rw [prEvent_forgeryBodyOver_eq_realCallBody hn B publicParam hu]
  have h' := (h hn B publicParam w v u hu hg).prEvent_eq fun p => p.1 = true ∨
    ∃ t ∈ p.2, ∃ x : {x : TopX C D // TopMatched D x}, topEnc D v x.1 = t
  rw [prEvent_map, prEvent_map] at h'
  refine (le_of_eq h').trans (prEvent_mono _ _ _ fun z hz => ?_)
  rcases hz with hz | hz
  · left
    simp only [winOrHit, callFlags, hz, Bool.true_or]
  · exact Or.inr hz

/-- **The top session claim from the law of the parts and the joint identity**, within the
quorum encoding limit. -/
theorem topSessionEmulation_of_realPartsLaw (Th : HashInput → HashOutput) (hn : C.n ≤ 32)
    (parts : ∀ D : Coalition C, RealPartsLaw D Th) (joint : TopJointIdentity (C := C) Th) :
    topSessionEmulation (C := C) Th :=
  topSessionEmulation_of_parts Th hn (fun D => topPartsIdealLaw_of_realPartsLaw (parts D)) joint

end ThresholdLeanXmss.Dkg.TreeGeneration.TopParts
