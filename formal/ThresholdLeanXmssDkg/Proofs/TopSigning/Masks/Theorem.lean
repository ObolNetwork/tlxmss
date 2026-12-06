module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Masks.Body

/-!
# The top session pad in PRAWNS Game 2

Permuting the mask columns preserves the joint law of the win and charged byte log for real and
simulated parts.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration.TopMask

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec TopParts
attribute [local instance] Classical.propDecidable
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys

variable {C : Committee} {D : Coalition C}

private theorem covered_mono {X α : Type} {S T : Finset HashInput} {oa : OracleComp (DeriveSpec X) α}
    (h : Covered S oa) (hs : S ⊆ T) : Covered T oa := by
  apply h.mono
  rintro ((n | b) | x) ht
  · trivial
  · exact hs ht
  · trivial

private def restrict {α : Type} (enc : TopX C D → HashInput) (oa : OracleComp (DeriveOverSpec (TopX C D)) α) :=
  simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl oa)

private theorem split_law {α : Type} (K : (Cell D → HashOutput) → ProbComp α) :
    ($ᵗ (Cell D → HashOutput) >>= K) =ᵈ (do
      let out ← $ᵗ (Outside D)
      let f ← $ᵗ (Columns (Slot D))
      K (assemble D out f)) := by
  have eqn := (assemble_uniform D).symm.bind_left K
  simpa only [bind_assoc,pure_bind] using eqn

private theorem fixed_eq (E : Tables D) (hn : C.n ≤ 32) {w : SeedPriv C} (hc : E.charged = topDset D w)
    (hu : TopPlaceholders D w E.u) (B : TopForger HashSpec C) (P : BitVec 128) :
    let v := mergePriv D w (placePriv D E.u)
    let r := realCallBody (namedOver D E.u) D forgerOver B P v.term v.pair
    let l := lazyCallBody (namedOver D E.u) D forgerOver B P v.term v.pair
    ($ᵗ (Cell D → HashOutput) >>= fun f => (simulateQ (fixedImpl E.charged E.bytes f) (restrict E.enc r)).run []) =ᵈ
      ($ᵗ (Cell D → HashOutput) >>= fun f => (simulateQ (fixedImpl E.charged E.bytes f) (restrict E.enc l)).run []) := by
  intro v r l
  let K := fun (oa : OracleComp (DeriveOverSpec (TopX C D)) (Tsig.TopTree × Bool × List (unifSpec + HashSpec).Domain × Bool)) (f : Cell D → HashOutput) => (simulateQ logImpl (simulateQ (lower E f) oa)).run []
  have norm : ∀ oa f, (simulateQ (fixedImpl E.charged E.bytes f) (restrict E.enc oa)).run [] = K oa f := by
    intros
    simp only [K,lower,QueryImpl.simulateQ_compose,restrict,record_eval]
  simp only [norm]
  refine (split_law (K r)).trans (EvalDistEq.trans ?_ (split_law (K l)).symm)
  apply EvalDistEq.bind_right
  intro out
  let d := dealer E out P v
  let root := roots E out d
  have same : ∀ f, K r (assemble D out f) = K l (assemble D out (permuted E d out root f)) := by
    intro f
    exact congrArg (fun a => (simulateQ logImpl a).run []) (body_eq E out P hn hc hu B f)
  simp only [same]
  have eqn := (permuted_uniform (E := E) d out root).bind_left (fun f => K l (assemble D out f))
  simpa only [bind_map_left] using eqn

/-- The real and lazy top parts have exactly the same joint win and charged byte log. -/
private theorem maskPadsLaw (D : Coalition C) (Th : HashInput → HashOutput) : TopParts.MaskPadsLaw D Th := by
  intro hn B P w v u hu _
  let priv := mergePriv D w (placePriv D u)
  let real := realCallBody (namedOver D u) D forgerOver B P priv.term priv.pair
  let lazyBody := lazyCallBody (namedOver D u) D forgerOver B P priv.term priv.pair
  let r := restrict (topEnc D v) real
  let l := restrict (topEnc D v) lazyBody
  obtain ⟨Sr,hr⟩ := exists_covered r
  obtain ⟨Sl,hl⟩ := exists_covered l
  let S := Sr ∪ Sl
  let init : DeriveState (Cell D) := ⟨baseCache Th,∅,[]⟩
  have ehr := eagerLaw (X := Cell D) (topDset D w) S r (covered_mono hr Finset.subset_union_left) init
  have ehl := eagerLaw (X := Cell D) (topDset D w) S l (covered_mono hl Finset.subset_union_right) init
  have full := ehr.trans (EvalDistEq.trans (EvalDistEq.bind_right _ (fun g =>
    fixed_eq (⟨u,topEnc D v,fillBytes S (baseCache Th) g,topDset D w⟩ : Tables D) hn rfl hu B P)) ehl.symm)
  have proj := full.map (fun z => (z.1.2.1,z.2))
  simp only [Functor.map_map] at proj
  exact proj

/-- Within the quorum encoding limit, the joint identity suffices for top session emulation. -/
theorem emulation (Th : HashInput → HashOutput) (hn : C.n ≤ 32) (joint : TopJointIdentity (C := C) Th) :
    topSessionEmulation (C := C) Th :=
  TopParts.topSessionEmulation_of_maskPadsLaw Th hn (fun D => maskPadsLaw D Th) joint

end ThresholdLeanXmss.Dkg.TreeGeneration.TopMask
