module

public import ThresholdLeanXmssDkg.Proofs.ReductionBudget.Sign
public import ThresholdLeanXmssDkg.Proofs.ReductionBudget.Ceremony

/-!
# The count after the ideal seed phase

Each admitted ceremony uses its network budget once.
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

variable {C : Committee} {E : Type} [Field E] [Algebra Bit E]
variable (aes : Aes) (D : Coalition C) (K : Constants C E) (circuits : RowCircuits)
  (settings : Settings) (ceremonies : ℕ)

private abbrev IdealQueries.seedCellCount := WorldCounted (C := C) (hs := HashSpec) (SeedGenCell C)

open IdealQueries (seedCellCount)

private def mainHash (C : Committee) (σ : Type) :
    ((unifSpec + StreamWorld HashSpec C) + ((CeremonySpec C + SignSpec C) + StateSpec σ)).Domain → Prop
  | .inl (.inr _) => True
  | _ => False

private theorem changePredicate {ι α : Type} {hs : OracleSpec ι} {oa : OracleComp hs α}
    {p q : ι → Prop} [dp : DecidablePred p] (dq : DecidablePred q) (eq : q = p) {n : ℕ}
    (hb : IsQueryBoundP oa p n) : @IsQueryBoundP _ _ _ oa q dq n := by
  subst q
  cases Subsingleton.elim dq dp
  exact hb

omit [Field E] [Algebra Bit E] in
private theorem mainBudget (A : DkgForger HashSpec C E) (main : ℕ)
    (h : IsQueryBoundP A.main (IsForgerHash HashSpec C A.net.State) main) :
    @IsQueryBoundP _ _ _ (A.toCeremony (romHash C aes).toHash D).liftStreams.main
      (IsMainHash (StreamWorld HashSpec C) C (signOracle (romHash C aes).toHash D).liftStreams A.net.State) (fun _ => Classical.propDecidable _) main := by
  rw [dealerMain_eq]
  have he : IsMainHash (StreamWorld HashSpec C) C (signOracle (romHash C aes).toHash D).liftStreams
        A.net.State = mainHash C A.net.State := by
    funext t
    rcases t with (n | x) | t <;> rfl
  suffices hb : IsQueryBoundP (simulateQ (dealerQuery C A.net.State) A.main >>= fun forgery =>
      query (spec := (unifSpec + StreamWorld HashSpec C) + ((CeremonySpec C + SignSpec C) +
        StateSpec A.net.State)) (.inr (.inl (.inr (.test forgery))))) (mainHash C A.net.State) main by
    exact @changePredicate _ _ _ _ _ _ (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _) he _ hb
  apply IsQueryBoundP.mono (n := main + 0) _ (Nat.add_zero _).le
  apply isQueryBoundP_bind (n := main) (m := 0)
  · apply isQueryBoundP_simulateQ_of_step _ (IsForgerHash HashSpec C A.net.State) _ _ _ _ h
    intro t
    rcases t with (n | x) | ((tree | (r | r)) | t)
    all_goals first
      | exact (isQueryBoundP_query_iff _ _ _).2 fun e => (e : False).elim
      | exact (isQueryBoundP_query_iff _ _ _).2 fun _ => by simp [IsForgerHash]
  · intro _ _
    exact (isQueryBoundP_query_iff _ _ _).2 fun e => (e : False).elim

private theorem bindPair {ι α β σ : Type} {hs : OracleSpec ι} (oa : OracleComp hs α)
    (P : ι → Prop) (n : ℕ) (h : IsQueryBoundP oa P n) (f : α → β × σ)
    (Φ : σ → ℕ) (k : ℕ) (hk : ∀ a, Φ (f a).2 ≤ k) :
    IsQueryBoundP (oa >>= fun a => pure (f a)) P n ∧
      ∀ z ∈ support (oa >>= fun a => pure (f a)), Φ z.2 ≤ k := by
  constructor
  · exact (isQueryBoundP_bind (m := 0) h fun _ _ => isQueryBoundP_pure _ _ _).mono (Nat.add_zero _).le
  · intro z hz
    obtain ⟨a, rfl⟩ := exists_eq_of_mem_support_bind_pure oa f hz
    exact hk a

omit [Field E] [Algebra Bit E] in
private theorem deliveredMain {ι : Type} {hs : OracleSpec ι} {X : AuxOracle hs C}
    (A : CeremonyAdversary hs C E X) (hash : Hash C (OracleComp (unifSpec + hs)))
    (program : ℕ → Tree → OracleComp (unifSpec + hs) (C.Party → PartyM hs C E RealSpec GenTree))
    (monitor : (C.Party → Option (Tsig.Keys C)) → Tree → (C.Party → Option GenTree) →
      OracleComp (unifSpec + hs) Bool)
    (P : (unifSpec + hs).Domain → Prop) (hc : ∀ n, ¬ P (.inl n))
    (unitCost main : ℕ)
    (he : ∀ tree (s : CeremonyState C A.net.State X.State),
      let run := (TreeGeneration.deliveredRequest publicRoles hash circuits settings D ceremonies program monitor
        A.net tree).run s
      IsQueryBoundP run P (if s.held.kept.length < ceremonies then unitCost else 0) ∧
        ∀ p ∈ support run, p.2.held.kept.length = s.held.kept.length +
          (if s.held.kept.length < ceremonies then 1 else 0))
    (hm : IsQueryBoundP A.main (IsMainHash hs C X A.net.State) main)
    (hx : ∀ held st x, IsQueryBoundP (X.answer held st x) P 0)
    (s : CeremonyState C A.net.State X.State) :
    IsQueryBoundP ((simulateQ (TreeGeneration.deliveredImpl publicRoles hash circuits settings D ceremonies program monitor A) A.main).run s)
      P ((ceremonies - s.held.kept.length) * unitCost + main) := by
  let Φ := fun s : CeremonyState C A.net.State X.State => (ceremonies - s.held.kept.length) * unitCost
  have h := isQueryBoundP_simulateQ_run_potential
    (TreeGeneration.deliveredImpl publicRoles hash circuits settings D ceremonies program monitor A) P (IsMainHash hs C X A.net.State)
    (fun _ => False) 0 Φ (fun t s => ?_) A.main main 0 s hm
    (by convert isQueryBoundP_of_not (fun _ h => h) A.main)
  · simpa [Φ] using h
  rcases t with (n | x) | ((tree | x) | (_ | st))
  · refine ⟨0, Nat.zero_le _, ?_⟩
    exact bindPair (liftM ((unifSpec + hs).query (.inl n))) P 0
      ((isQueryBoundP_query_iff _ _ _).2 fun q => (hc n q).elim) (fun a => (a, s)) Φ _
      (fun _ => by simp [IsMainHash])
  · refine ⟨1, by simp [IsMainHash], ?_⟩
    exact bindPair (liftM ((unifSpec + hs).query (.inr x))) P 1
      ((isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos) (fun a => (a, s)) Φ _
      (fun _ => by simp [IsMainHash])
  · obtain ⟨hc, hl⟩ := he tree s
    by_cases hlt : s.held.kept.length < ceremonies
    · have hk : ceremonies - s.held.kept.length = (ceremonies - (s.held.kept.length + 1)) + 1 := by omega
      refine ⟨unitCost, ?_, by rw [ite_eq_left hlt] at hc; exact hc, ?_⟩
      · simp [Φ, hk, Nat.add_mul, IsMainHash]
      · intro p hp
        have len := hl p hp
        simp only [hlt, ite_true] at len
        simp [Φ, len, hk, Nat.add_mul, IsMainHash]
    · refine ⟨0, Nat.zero_le _, by rw [ite_eq_right hlt] at hc; exact hc, ?_⟩
      intro p hp
      have len := hl p hp
      simp only [hlt, ite_false, Nat.add_zero] at len
      simp [Φ, len, IsMainHash]
  · refine ⟨0, Nat.zero_le _, ?_⟩
    have haux : ((auxRequest publicRoles X x).run (s : CeremonyState C A.net.State X.State)) =
        (X.answer s.held s.aux x >>= fun a => pure (a.1, { s with aux := a.2 })) := by
      simp [auxRequest, publicRoles]
    change IsQueryBoundP ((auxRequest publicRoles X x).run s) P 0 ∧ _
    simp only [show (TreeGeneration.deliveredImpl publicRoles hash circuits settings D ceremonies program monitor A
      (.inr (.inl (.inr x)))).run s = (auxRequest publicRoles X x).run s from rfl, haux, IsMainHash, ite_false, Nat.add_zero, Nat.sub_zero]
    exact bindPair (X.answer s.held s.aux x) P 0 (hx _ _ _)
      (fun a => (a.1, { s with aux := a.2 })) Φ _ (fun _ => Nat.le_add_right (Φ s) _)
  · refine ⟨0, Nat.zero_le _, isQueryBoundP_pure _ _ _, fun p hp => ?_⟩
    have he : p = (s.adversary, s) := (mem_support_pure_iff _ _).1 hp
    simp [he, IsMainHash]
  · refine ⟨0, Nat.zero_le _, isQueryBoundP_pure _ _ _, fun p hp => ?_⟩
    have he : p = (PUnit.unit, { s with adversary := st }) := (mem_support_pure_iff _ _).1 hp
    simp [he, Φ, IsMainHash]

/-- The rest of the ideal process spends only the forger's hash calls at seed-generation cells. -/
theorem idealRestSeedGenCounted : IdealRestSeedGenCounted aes K circuits settings ceremonies := by
  intro D A step main hr hm z
  obtain ⟨state, keys, ok⟩ := z
  unfold idealRest
  refine (isQueryBoundP_bind (n := 0) (m := ceremonies * (baseTreeFuel C circuits settings + 1) * step + main)
    (liftComp_seedGenFree _) fun fresh _ => ?_).mono (by omega)
  refine (isQueryBoundP_bind (n := 0) (m := ceremonies * (baseTreeFuel C circuits settings + 1) * step + main)
    (liftComp_seedGenFree _) fun pairs _ => ?_).mono (by omega)
  rw [isQueryBoundP_map_iff]
  let dealt := fun i => (keys i).map (ThresholdLeanXmss.Mpc.hiddenKeys D fresh pairs i)
  simpa only [dealt, ceremonySeedState, List.length_nil, Nat.sub_zero, Nat.mul_assoc] using
    deliveredMain D circuits settings ceremonies (A.toCeremony (romHash C aes).toHash D).liftStreams
      (hiddenHash (romHash C aes) D) (dealerCeremonyParties (hiddenHash (romHash C aes) D)
        K circuits settings D (gameSeeds D (committed ok dealt)) (gameSeeds D (committed ok keys))
          (committed ok keys)) noBaseMonitor.tree (seedCellCount (C := C)) (fun _ h => h) _ main
      (delivered_count aes D K circuits settings _ _ _ ceremonies _ step
        (fun st sent => liftStreams_netHash_bound (hr st sent)))
      (mainBudget aes D A main hm) (fun held st x => liftStreams_bound (signOracle_seedGenFree aes D held st x))
      (ceremonySeedState D state (fun i => (keys i).map (ThresholdLeanXmss.Mpc.hiddenKeys D fresh pairs i)) ok (signAux (romHash C aes).lanes D).init)

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount
