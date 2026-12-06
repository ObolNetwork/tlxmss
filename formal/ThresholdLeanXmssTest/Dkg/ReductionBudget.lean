module

public import ThresholdLeanXmssTest.Dkg.SingletonBudget
public import ThresholdLeanXmssTest.Dkg.HashBudget

/-!
# Exact cost after the top-session wrapper

Preparing the public input hashes one commitment per top key.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount

open ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open OracleComp OracleSpec PFunctor.FreeM

attribute [local instance] Classical.propDecidable
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys

variable {C : Committee} {E : Type} [Field E] [Algebra Bit E]

def extCharge (C : Committee) (t : (ForgerSpec C).Domain) : ℕ :=
  if Tsig.IsAdversaryHash HashSpec C t then 1 else 0

private theorem public_lift {α : Type} (oa : OracleComp SetupSpec α) {n : ℕ}
    (h : ExactCalls byteCharge oa n) : ExactCalls (extCharge C) (ReductionM.lift (C := C) oa) n := by
  unfold ReductionM.lift liftComp
  refine h.simulate _ ?_
  intro t
  rcases t with k | x <;> exact tracks_query _ fun _ => rfl

private theorem public_top (p : PublicParam) (top : Tsig.TopTree)
    (first second : Fin (2 ^ LAYER_HEIGHT) × Fin V → BitVec 128) (ρ : Fin (2 ^ LAYER_HEIGHT) → Digest) :
    ExactCalls (extCharge C) (ReductionM.lift (C := C) (forgerTop (Tsig.romHash C) p top first second ρ))
      (2 ^ LAYER_HEIGHT) := by
  apply public_lift
  unfold forgerTop
  refine ExactCalls.bind (m := 0) (vector_exact _ _ fun i => ?_) (fun _ => tracks_pure _ rfl)
  unfold commitmentAt
  refine ExactCalls.bind (n := 1) (m := 0) ?_ (fun _ => tracks_pure _ rfl)
  rintro ⟨_,_⟩
  rfl

private theorem wrapperPath {α : Type} (D : Coalition C) (data : Dealt C) (p : PublicParam)
    (oa : OracleComp (TopForgerSpec C) α) (flag : Bool) :
    Tracks (extCharge C) ((simulateQ (topReductionImpl (Tsig.romHash C) D data p) oa).run flag)
      fun z k => ∃ path : Path oa, output oa path = z.1 ∧ Path.charge topCharge oa path ≤ k := by
  induction oa using OracleComp.inductionOn generalizing flag with
  | pure a =>
    simp only [simulateQ_pure,StateT.run_pure]
    exact tracks_pure _ ⟨PUnit.unit,rfl,le_rfl⟩
  | query_bind t f ih =>
    simp only [simulateQ_bind,simulateQ_spec_query,StateT.run_bind]
    have op : Tracks (extCharge C) ((topReductionImpl (Tsig.romHash C) D data p t).run flag)
        (fun _ k => topCharge t ≤ k) := by
      rcases t with (n|x)|r
      · exact fun _ => Nat.zero_le _
      · simp only [topReductionImpl,StateT.run_lift]
        refine Tracks.bind (tracks_query _ (fun _ => rfl : ∀ _ : HashSig.HashOutput, extCharge C (.inl (.inr x)) = 1)) ?_
        rintro _ _ rfl
        exact tracks_pure _ le_rfl
      · exact fun _ => Nat.zero_le _
    refine Tracks.bind op ?_
    rintro ⟨a,st⟩ k ha
    refine (ih a st).weaken ?_
    rintro z m ⟨u,hu,hm⟩
    exact ⟨⟨a,u⟩,hu,Nat.add_le_add ha hm⟩

private theorem lower (aes : Aes) (K : Constants single E) (fg : Tsig.Forgery) (out : Tsig.PublicOutput) :
    Tracks (extCharge single) ((dkgReduction noCoalition K testCircuits testSettings 1 aes (oneForger E fg)).main out)
      fun _ k => 23330814 ≤ k := by
  simp only [dkgReduction,topReduction,topReductionRun,map_eq_bind_pure_comp,bind_assoc]
  iterate 6
    refine Tracks.bind (Q := fun _ _ => True) (fun _ => trivial) ?_
    intro _ _ _
  refine Tracks.bind (public_top _ _ _ _ _) ?_
  rintro top _ rfl
  refine Tracks.bind (wrapperPath _ _ _ _ _) ?_
  rintro z k ⟨path,_,hk⟩
  have he := oneForger_exact aes K fg _ path
  rw [he] at hk
  exact tracks_pure _ (by unfold LAYER_HEIGHT; omega)

/-- `dkgReduction` meets the hash clause of `DkgSecurityPreservation` plus `2^16 - 2` calls for each
ceremony at one operator. -/
theorem wrapped_singletonCorrection (aes : Aes) (D : Coalition C) (K : Constants C E)
    (circuits : RowCircuits) (settings : Settings) (ceremonies : ℕ) (A : DkgForger HashSpec C E) (q r s : ℕ)
    (hq : DkgForgerHashBounded circuits settings ceremonies A q)
    (hr : DkgForgerRequestBounded A r) (hs : DkgForgerTopBounded A s) (out : Tsig.PublicOutput) :
    IsQueryBoundP ((dkgReduction D K circuits settings ceremonies aes A).main out) (Tsig.IsAdversaryHash HashSpec C)
      (q + dkgOverhead C ceremonies + ceremonies * (if C.n = 1 then 2 ^ LAYER_HEIGHT - 2 else 0) + s * topRequestCalls C) := by
  have hb := topReduction_hash D (dkgReductionTop D K circuits settings ceremonies aes A) _ s
    (singletonCorrection aes K circuits settings ceremonies D A q hq)
    (dkgReductionTopIn_top (byteWorld aes) D K circuits settings ceremonies A r s hr hs) out
  apply hb.mono
  unfold dkgOverhead
  rw [Nat.mul_add]
  omega

/-- At one operator, one ceremony and no request, `dkgReduction` makes exactly 23,330,814 hash calls
on each path, the commitments of its start included. -/
theorem wrapped_exact (aes : Aes) (K : Constants single E) (fg : Tsig.Forgery) (out : Tsig.PublicOutput) :
    ExactCalls (extCharge single) ((dkgReduction noCoalition K testCircuits testSettings 1 aes (oneForger E fg)).main out)
      23330814 := by
  obtain ⟨hq,hr,hs⟩ := oneForger_budgets E fg testCircuits testSettings 1
  have hu := wrapped_count aes K testCircuits testSettings 1 noCoalition (oneForger E fg) 0 0 0 hq hr hs out
  intro path
  have hi := charge_le_of_bound _ _ hu path
  rw [(singleton_count single rfl).2.2.1] at hi
  rw [show 2 ^ LAYER_HEIGHT = 65536 from by unfold LAYER_HEIGHT; decide, Nat.zero_mul] at hi
  exact Nat.le_antisymm hi (lower aes K fg out path)

/-- At one operator with no request, `dkgReduction` breaks the hash clause of
`DkgSecurityPreservation` by 65,534 calls. -/
theorem wrapped_refutes (aes : Aes) (K : Constants single E) (out : Tsig.PublicOutput) :
    ¬ IsQueryBoundP ((dkgReduction noCoalition K testCircuits testSettings 1 aes (oneForger E testForgery)).main out)
      (Tsig.IsAdversaryHash HashSpec single) (0 + dkgOverhead single 1 + 0 * topRequestCalls single) := by
  intro hb
  let run := (dkgReduction noCoalition K testCircuits testSettings 1 aes (oneForger E testForgery)).main out
  have nonempty : Nonempty (Path run) := by
    refine ⟨Path.ofHandler (fun t => ?_) run⟩
    rcases t with (n|x)|r
    · exact (0 : Fin (n+1))
    · exact (0 : HashSig.HashOutput)
    · cases r <;> exact none
  obtain ⟨path⟩ := nonempty
  have hi := charge_le_of_bound _ _ hb path
  change Path.charge (extCharge single) run path ≤ _ at hi
  have he : Path.charge (extCharge single) run path = 23330814 := wrapped_exact aes K testForgery out path
  rw [he,dkgOverhead,(singleton_count single rfl).2.1] at hi
  unfold LAYER_HEIGHT at hi
  omega

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount
