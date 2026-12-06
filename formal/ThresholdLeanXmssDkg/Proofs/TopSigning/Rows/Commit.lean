module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Rows.Commute
public import ThresholdLeanXmssDkg.Proofs.TopSigning.Rows.Row

/-!
# The commitments commute

A computation whose calls are all byte calls outside `Dset` commutes with each run
(`commutes_of_freeCalls`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput ofFnInOrder)
open EthLib.Cryptography.Hash.Keccak (lanesBytes)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

section Generic

variable {X : Type} [DecidableEq X] {Dset : Set HashInput}

/-- A byte call outside `Dset`. -/
def IsFreeCall (Dset : Set HashInput) : (DeriveSpec X).Domain → Prop
  | .inl (.inr b) => b ∉ Dset
  | _ => False

/-- A computation that makes only byte calls outside `Dset` commutes with each run. -/
private theorem commutes_of_freeCalls {α : Type} (oa : OracleComp (DeriveSpec X) α)
    (h : IsQueryBoundP oa (fun t => ¬ IsFreeCall Dset t) 0) : Commutes Dset oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact commutes_pure a
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    have ht : IsFreeCall Dset t := not_not.1 (h.1.resolve_right (lt_irrefl 0))
    have hk : ∀ u, IsQueryBoundP (k u) (fun t => ¬ IsFreeCall Dset t) 0 := fun u => by
      simpa [ht] using h.2 u
    rcases t with (n | b) | x
    · exact ht.elim
    · exact commutes_bind (oa := ((DeriveSpec X).query (.inl (.inr b)) : OracleComp (DeriveSpec X) HashOutput))
        (commutes_byte b ht) fun u => ih u (hk u)
    · exact ht.elim

end Generic

variable {C : Committee} (D : Coalition C) (u : {n : KeyName C // Hidden D n} → Seed) (w : SeedPriv C)

/-- A byte call outside `topDset` in `DeriveOverSpec`. -/
def IsFreeByte : (DeriveOverSpec (TopX C D)).Domain → Prop
  | .inr (.inl b) => b ∉ topDset D w
  | _ => False

/-- Restricting hidden calls to matched cells preserves the absence of charged calls in a
computation that uses only free byte calls. -/
theorem freeCalls_restrict (enc : TopX C D → HashInput) {α : Type} (oa : OracleComp (DeriveOverSpec (TopX C D)) α)
    (h : IsQueryBoundP oa (fun t => ¬ IsFreeByte D w t) 0) :
    IsQueryBoundP (simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl oa))
      (fun t => ¬ IsFreeCall (topDset D w) t) 0 := by
  have step2 : ∀ t, IsQueryBoundP (deriveRestrictImpl enc (TopMatched D) t)
      (fun t => ¬ IsFreeCall (topDset D w) t) (if ¬ IsFreeCall (topDset D w) t then 1 else 0) := by
    intro t
    rcases t with (n | b) | x
    · exact (isQueryBoundP_query_iff _ _ _).2 fun _ => by simp [IsFreeCall]
    · exact (isQueryBoundP_query_iff _ _ _).2 fun hb => by simp [IsFreeCall] at hb ⊢; simp [hb]
    · by_cases hm : TopMatched D x
      · simp only [deriveRestrictImpl, hm, dite_true]
        exact (isQueryBoundP_query_iff _ _ _).2 fun _ => by simp [IsFreeCall]
      · simp only [deriveRestrictImpl, hm, dite_false]
        exact (isQueryBoundP_query_iff _ _ _).2 fun _ => by simp [IsFreeCall]
  have step1 : ∀ t, IsQueryBoundP (deriveOverImpl t)
      (fun t => ¬ IsFreeCall (topDset D w) t) (if ¬ IsFreeByte D w t then 1 else 0) := by
    intro t
    rcases t with n | b | x
    · exact (isQueryBoundP_query_iff _ _ _).2 fun _ => by simp [IsFreeByte]
    · exact (isQueryBoundP_query_iff _ _ _).2 fun hb => by
        simp [IsFreeCall] at hb
        simp [IsFreeByte, hb]
    · exact (isQueryBoundP_query_iff _ _ _).2 fun _ => by simp [IsFreeByte]
  have h1 := isQueryBoundP_simulateQ_of_step deriveOverImpl (fun t => ¬ IsFreeByte D w t)
    (fun t => ¬ IsFreeCall (topDset D w) t) (fun t => by convert step1 t) oa 0 (by convert h)
  convert isQueryBoundP_simulateQ_of_step (deriveRestrictImpl enc (TopMatched D))
    (fun t => ¬ IsFreeCall (topDset D w) t) (fun t => ¬ IsFreeCall (topDset D w) t) (fun t => by convert step2 t) _ 0 h1

/-- A lane input whose domain byte is zero lies outside the charged byte inputs. -/
theorem namedOver_lanes_freeByte (x : Array UInt64) (hx : (lanesBytes x)[24]? = some 0) :
    IsQueryBoundP ((namedOver D u).lanes x) (fun t => ¬ IsFreeByte D w t) 0 := by
  have hq : IsQueryBoundP (simulateQ deriveBackImpl (simulateQ (liftDerive (X := TopX C D))
      (liftM (liftM (HashSpec.query (lanesBytes x)) : OracleComp HashSpec _) : OracleComp (unifSpec + HashSpec) _)))
      (fun t => ¬ IsFreeByte D w t) 0 := by
    rw [named_byte_eq]
    refine (isQueryBoundP_query_iff _ _ _).2 fun h => (h fun ⟨k, q, _, e⟩ => ?_).elim
    rcases q with y | ⟨y, message, J⟩
    · exact ne_of_byte24 hx (prfInput_byte k y) (by decide) e
    · exact ne_of_byte24 hx (maskInput_byte k y message J) (by decide) e
  simp only [namedOver, namedTsig, Mpc.mapHash, Reduction.MapMonad.mapHash, Tsig.romHash,
    Tsig.Hash.ofBytes, EthLib.Cryptography.HashSig.queryLanes, EthLib.Cryptography.HashSig.oracleHash,
    simulateQ_map]
  exact hq

/-- The commitment of `namedOver` on the matched cells commutes with each run. -/
private theorem commutes_commitmentAt (enc : TopX C D → HashInput) (publicParam : PublicParam) (layer : Layer)
    (e : UInt32) (ρ : Digest) :
    Commutes (topDset D w) (simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
      (commitmentAt (namedOver D u) publicParam layer e ρ))) :=
  commutes_of_freeCalls _ (freeCalls_restrict D w enc _
    (isQueryBoundP_bind_zero _ _ (namedOver_lanes_freeByte D u w _
      (lanesBytes_commitment_byte publicParam layer e ρ)) fun _ => isQueryBoundP_pure _ _ _))

/-- **The commitments of the dealer move after the reads of `F` at the randomizers**, for the law
of the output and the end state, before each continuation. -/
theorem dealerCommitments_interchange (enc : TopX C D → HashInput) (publicParam : PublicParam)
    (seeds : C.Term → Seed) {δ : Type} [MeasurableSpace (δ × DeriveState {x : TopX C D // TopMatched D x})]
    (k : Vector Digest (2 ^ LAYER_HEIGHT) → OracleComp (DeriveSpec {x : TopX C D // TopMatched D x}) δ)
    (s : DeriveState {x : TopX C D // TopMatched D x}) :
    𝒟[(simulateQ (deriveIdealImpl (topDset D w))
        (simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
          (ofFnInOrder (2 ^ LAYER_HEIGHT) fun j => do
            commitmentAt (namedOver D u) publicParam .top (UInt32.ofNat j.val)
              (← Tsig.F (namedOver D u) seeds (.randomizer .top (UInt32.ofNat j.val))))) >>= k)).run s] =
      𝒟[(simulateQ (deriveIdealImpl (topDset D w))
        (simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
          (ofFnInOrder (2 ^ LAYER_HEIGHT) fun j =>
            Tsig.F (namedOver D u) seeds (.randomizer .top (UInt32.ofNat j.val)))) >>= fun opened =>
          simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
            (ofFnInOrder (2 ^ LAYER_HEIGHT) fun j =>
              commitmentAt (namedOver D u) publicParam .top (UInt32.ofNat j.val) opened[j])) >>= k)).run s] := by
  have hR : ∀ {β : Type} (n : ℕ) (f : Fin n → OracleComp (DeriveOverSpec (TopX C D)) β),
      simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl (ofFnInOrder n f)) =
        ofFnInOrder n fun j => simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl (f j)) := by
    intro β n f
    rw [map_ofFnInOrder (simulateQ_isMonadHom _), map_ofFnInOrder (simulateQ_isMonadHom _)]
  have hRb : ∀ {α β : Type} (n : ℕ) (A : Fin n → OracleComp (DeriveOverSpec (TopX C D)) α)
      (B : Fin n → α → OracleComp (DeriveOverSpec (TopX C D)) β),
      simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
        (ofFnInOrder n fun j => A j >>= B j)) =
        ofFnInOrder n fun j => simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl (A j)) >>=
          fun a => simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl (B j a)) := by
    intro α β n A B
    rw [hR]
    simp only [simulateQ_bind]
  rw [hRb, hR]
  simp only [hR]
  exact deriveIdeal_ofFnInOrder_interchange _ _ _
    (fun j ρ => commutes_commitmentAt D u w enc publicParam .top _ ρ) k s

end ThresholdLeanXmss.Dkg.TreeGeneration
