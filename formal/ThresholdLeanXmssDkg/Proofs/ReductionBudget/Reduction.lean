module

public import ThresholdLeanXmssDkg.Proofs.ReductionBudget.Run
public import ThresholdLeanXmssDkg.Proofs.ReductionBudget.Seed

/-!
# The hash budget of the reduction through the byte table

A forger pays its own network and main budget.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys

variable {C : Committee} {E : Type}

private theorem liftHash {α : Type} (x : TableM C α) (u : TableState C) (n : ℕ)
    (h : IsQueryBoundP (x.run u) (Tsig.IsAdversaryHash HashSpec C) n) :
    IsQueryBoundP ((liftTable x).run u) (IsTopForgerHash HashSpec C) n := by
  change IsQueryBoundP (simulateQ toTopForger (x.run u)) _ n
  have hx := isQueryBoundP_simulateQ_of_step (β := α × TableState C) toTopForger
    (Tsig.IsAdversaryHash HashSpec C) (IsTopForgerHash HashSpec C)
  rw [show (fun t => Classical.propDecidable (IsTopForgerHash HashSpec C t)) = inferInstanceAs
      (DecidablePred (IsTopForgerHash HashSpec C)) from Subsingleton.elim _ _,
    show (fun t => Classical.propDecidable (Tsig.IsAdversaryHash HashSpec C t)) = inferInstanceAs
      (DecidablePred (Tsig.IsAdversaryHash HashSpec C)) from Subsingleton.elim _ _] at hx
  apply hx _ _ _ h
  intro t
  rcases t with (k | x) | r
  all_goals exact (isQueryBoundP_query_iff _ _ _).2 (by first | intro h; exact (h : False).elim | simp [Tsig.IsAdversaryHash])

/-- Lifting the table computation into the actual top oracle preserves its forwarded-hash budget. -/
private theorem liftSetupHash {α : Type} (x : SetupM C α) (u : TableState C) (n : ℕ)
    (h : IsQueryBoundP (x.run u) (IsNetHash HashSpec) n) :
    IsQueryBoundP ((liftTable (liftSetup x)).run u) (IsTopForgerHash HashSpec C) n :=
  liftHash _ _ _ (toForger_hash _ n (h.of_imp fun t ht => by cases t <;> simp_all [IsNetHash]))

private theorem operatorFree (r : Tsig.Request C) (u : TableState C) :
    IsQueryBoundP ((operatorCall r).run u) (Tsig.IsAdversaryHash HashSpec C) 0 := by
  unfold operatorCall
  simp only [StateT.run_lift, isQueryBoundP_query_bind_iff]
  exact ⟨Or.inl id, fun _ => isQueryBoundP_pure _ _ _⟩

/-- The initial bottom-tree requests in the reduction spend zero external hashes. -/
private theorem treeFree (u : TableState C) :
    IsQueryBoundP ((liftTable (treePhase (C := C))).run u) (IsTopForgerHash HashSpec C) 0 := by
  apply liftHash
  simp only [treePhase, StateT.run_bind, StateT.run_pure]
  exact (isQueryBoundP_bind (m := 0) (isQueryBoundP_run_mapM _ (fun _ => 0)
    (fun b u => operatorFree (.tree b) u) _ u) fun _ _ => isQueryBoundP_pure _ _ _).mono (by simp)

private theorem liftAction {σ α : Type} (x : TopTableM C α) (s : σ) (u : TableState C)
    (n : ℕ) (h : IsQueryBoundP (x.run u) (IsTopForgerHash HashSpec C) n) :
    let run := (fun z => (z.1.1, (z.1.2, z.2))) <$> (((StateT.lift x).run s).run u)
    IsQueryBoundP run (IsTopForgerHash HashSpec C) n ∧ ∀ z ∈ support run, z.2.1 = s := by
  dsimp only
  simp only [StateT.run_lift, StateT.run_bind, StateT.run_pure, map_bind, map_pure]
  constructor
  · exact (isQueryBoundP_bind (m := 0) h fun _ _ => isQueryBoundP_pure _ _ _).mono (Nat.add_zero _).le
  · intro z hz
    obtain ⟨_, _, h⟩ := (mem_support_bind_iff _ _ _).1 hz
    rw [mem_support_pure_iff] at h
    rw [h]

variable (aes : Aes) (D : Coalition C) [Field E] [Algebra Bit E] (K : Constants C E)
  (circuits : RowCircuits) (settings : Settings) (ceremonies : ℕ)
  (data : Dealt C) (seeds : C.Term → Seed) (keys : C.Party → Option (Tsig.Keys C))
  (A : DkgForger HashSpec C E) (step main : ℕ)
  (hr : ∀ state sent, IsQueryBoundP (A.net.round state sent) (IsNetHash HashSpec) step)
  (hm : IsQueryBoundP A.main (IsForgerHash HashSpec C A.net.State) main)

include hr hm in
private theorem mainCount (s : CeremonyState C A.net.State Unit) (u : TableState C) :
    IsQueryBoundP (((simulateQ (forgerTopImpl (byteWorld aes) D K circuits settings ceremonies data
      seeds keys A) A.main).run s).run u) (IsTopForgerHash HashSpec C)
        (ceremonies * ((baseTreeFuel C circuits settings + 1) * step + ceremonyCalls C) + main) := by
  rw [run_run_simulateQ_pairStateImpl, isQueryBoundP_map_iff]
  let per := (baseTreeFuel C circuits settings + 1) * step + ceremonyCalls C
  let Φ := fun su : CeremonyState C A.net.State Unit × TableState C => (ceremonies - su.1.held.kept.length) * per
  have walker := isQueryBoundP_simulateQ_run_potential (β := Tsig.Forgery)
    (pairStateImpl (forgerTopImpl (byteWorld aes) D K circuits settings ceremonies data seeds keys A))
    (IsTopForgerHash HashSpec C) (IsForgerHash HashSpec C A.net.State) (fun _ => False) 0 Φ
  rw [show (fun t => Classical.propDecidable (IsTopForgerHash HashSpec C t)) = inferInstanceAs
      (DecidablePred (IsTopForgerHash HashSpec C)) from Subsingleton.elim _ _] at walker
  have h := walker (fun t su => ?_) A.main main 0 (s,u) hm (by convert Dkg.isQueryBoundP_false A.main)
  · apply IsQueryBoundP.mono h
    simp only [Φ, Nat.mul_zero, Nat.add_zero]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right per (Nat.sub_le _ _)) _
  obtain ⟨s,u⟩ := su
  rcases t with (k | x) | ((tree | (r | r)) | (_ | st))
  · have hb : IsQueryBoundP (((byteWorld (C := C) aes).call true (.inl k)).run u) (IsNetHash HashSpec) 0 := by
      change IsQueryBoundP ((forwardCall (.inl k)).run u) _ 0
      simp only [forwardCall, StateT.run_lift, isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl id, fun _ => isQueryBoundP_pure _ _ _⟩
    obtain ⟨hc,hl⟩ := liftAction _ s u 0 (liftSetupHash _ u 0 hb)
    exact ⟨0, Nat.zero_le _, hc, fun p hp => by simp [Φ, hl p hp, IsForgerHash]⟩
  · have hb : IsQueryBoundP (((byteWorld aes).call true (.inr x)).run u) (IsNetHash HashSpec) 1 :=
      (streamCall_bound (C := C) aes true (.inr (.inl x)) u).mono (by split_ifs <;> omega)
    obtain ⟨hc,hl⟩ := liftAction _ s u 1 (liftSetupHash _ u 1 hb)
    exact ⟨1, by simp [IsForgerHash], hc, fun p hp => by simp [Φ, hl p hp, IsForgerHash]⟩
  · let request := (forgerCeremonyRequest (byteWorld aes) D K circuits settings ceremonies data seeds keys
      (liftNet A.net) tree).run s
    have ⟨hc,hl⟩ := ceremony_bound aes D K circuits settings ceremonies data seeds keys
      (liftNet A.net) step (fun st sent => liftStreams_bound ((hr st sent).of_imp
        (fun t h => by rcases t with _ | _; exact (h : False).elim; trivial))) tree s u
    let c := if s.held.kept.length < ceremonies then per else 0
    refine ⟨c, ?_, ?_, fun p hp => ?_⟩
    · by_cases hlt : s.held.kept.length < ceremonies
      · have hk : ceremonies - s.held.kept.length = (ceremonies - (s.held.kept.length + 1)) + 1 := by omega
        simp [c, hlt, Φ, hk, Nat.add_mul, IsForgerHash]
      · simp [c, hlt]
    · simp only [pairStateImpl, forgerTopImpl, StateT.run_mk, isQueryBoundP_map_iff]
      exact liftSetupHash request u c hc
    · obtain ⟨z, hz, rfl⟩ := mem_support_map_peel (fun z => (z.1.1, (z.1.2,z.2)))
        ((liftTable (liftSetup request)).run u) hp
      have hz' := support_simulateQ_subset toForger _ (support_simulateQ_subset toTopForger _ hz)
      have len := hl z hz'
      by_cases hlt : s.held.kept.length < ceremonies
      · have hk : ceremonies - s.held.kept.length = (ceremonies - (s.held.kept.length + 1)) + 1 := by omega
        simp [hlt] at len
        simp [c, hlt, Φ, len, hk, Nat.add_mul, IsForgerHash]
      · simp [hlt] at len
        simp [c, hlt, Φ, len, IsForgerHash]
  · have hb : IsQueryBoundP ((forgerSignRequest D data s r).run u) (Tsig.IsAdversaryHash HashSpec C) 0 := by
      cases r <;> simp only [forgerSignRequest] <;> (try split) <;>
        first | exact operatorFree _ _ | exact isQueryBoundP_pure _ _ _
    have ⟨hc, hl⟩ := liftAction _ s u 0 (liftHash _ _ _ hb)
    simp only [pairStateImpl, forgerTopImpl, StateT.run_mk, StateT.run_bind, StateT.run_get, pure_bind]
    exact ⟨0, Nat.zero_le _, hc, fun p hp => by simp [Φ, hl p hp, IsForgerHash]⟩
  · have hb : IsQueryBoundP ((forgerTopRequest D s r).run u) (IsTopForgerHash HashSpec C) 0 := by
      cases r <;> simp only [forgerTopRequest] <;> split
      all_goals first | exact isQueryBoundP_pure _ _ _
                      | exact (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl id, fun _ => isQueryBoundP_pure _ _ _⟩
    have ⟨hc, hl⟩ := liftAction _ s u 0 hb
    simp only [pairStateImpl, forgerTopImpl, StateT.run_mk, StateT.run_bind, StateT.run_get, pure_bind]
    exact ⟨0, Nat.zero_le _, hc, fun p hp => by simp [Φ, hl p hp, IsForgerHash]⟩
  · refine ⟨0, Nat.zero_le _, isQueryBoundP_pure _ _ _, fun p hp => ?_⟩
    have hh : p = (s.adversary, s, u) := (mem_support_pure_iff _ _).1 hp
    simp [hh, Φ, IsForgerHash]
  · refine ⟨0, Nat.zero_le _, isQueryBoundP_pure _ _ _, fun p hp => ?_⟩
    have hh : p = (PUnit.unit, { s with adversary := st }, u) := (mem_support_pure_iff _ _).1 hp
    simp [hh, Φ, IsForgerHash]

/-- The structural hash bound for the actual reduction, for any committee and number of ceremonies. -/
theorem reduction_count (q : ℕ) (hq : DkgForgerHashBounded circuits settings ceremonies A q)
    (pub : TopPublic C) :
    IsQueryBoundP ((dkgReductionTop D K circuits settings ceremonies aes A).main pub)
      (IsTopForgerHash HashSpec C) (q + ceremonies * ceremonyCalls C) := by
  obtain ⟨start, step, main, budget, hs, hr, hm⟩ := hq
  simp only [dkgReductionTop, dkgReductionTopIn, StateT.run'_eq, StateT.run_bind, isQueryBoundP_map_iff]
  refine (isQueryBoundP_bind (n := 0) (m := q + ceremonies * ceremonyCalls C) (treeFree _)
    fun bottom _ => ?_).mono (Nat.zero_add _).le
  refine (isQueryBoundP_bind (m := ceremonies * ((baseTreeFuel C circuits settings + 1) * step + ceremonyCalls C) + main) (liftSetupHash _ _ _ (forgerSetup_count aes D A.net step hr start hs
    pub bottom.1 bottom.2)) fun v _ => ?_).mono ?_
  · obtain ⟨⟨data, seeds, keys, st⟩, u⟩ := v
    exact run'_run_bound (mainCount aes D K circuits settings ceremonies data seeds keys A step main
      hr hm st u)
  · unfold ceremonyRounds at budget
    calc
      _ = (start + (setupRounds + 1 + ceremonies * (baseTreeFuel C circuits settings + 1)) * step + main) +
          ceremonies * ceremonyCalls C := by ring
      _ ≤ _ := Nat.add_le_add_right budget _

/-- The original hash allowance holds when at least two operators take part. -/
theorem dkgReductionTopHash_of_two_le (hn : 2 ≤ C.n) :
    DkgReductionTopHash aes K circuits settings ceremonies := by
  intro D A q hq pub
  exact (reduction_count aes D K circuits settings ceremonies A q hq pub).mono
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (ceremonyCalls_le hn)) _)

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount
