module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.Ideal

/-!
# The count of the setup calls of the rest of the dealt game

The rest of the dealt game calls the cells of the seed generation only in the hash calls of the
forger and in the rounds of its ceremonies (`dealtStreamRestCounted`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys

variable {C : Committee} {E : Type}

section NoSetup

/-- Each cell of the seed generation is a setup input. -/
theorem exists_setupBytes_of_seedGenCell {b : HashInput} (h : SeedGenCell C b) :
    ∃ q : SetupQuery C, setupBytes q = b := by
  rcases h with ⟨i, j, reveal, rfl⟩ | ⟨kind, parts, rfl⟩ | ⟨keys, rfl⟩
  · exact ⟨.commit .seedGen i j reveal, rfl⟩
  · exact ⟨.derive .seedGen kind parts, rfl⟩
  · exact ⟨.sharedKeys .seedGen keys, rfl⟩

/-- A computation with no setup call calls no cell of the seed generation. -/
private theorem isQueryBoundP_seedGen_of_noSetupCall {α : Type} {oa : OracleComp (unifSpec + HashSpec) α}
    (h : AllQueriesSatisfy oa (NoSetupCall C)) :
    IsQueryBoundP oa (HashCounted (SeedGenCell C)) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact isQueryBoundP_pure _ _ _
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at h
    have ht : ¬ HashCounted (SeedGenCell C) t := by
      rcases t with n | x
      · exact id
      · exact fun hx => h.1 (exists_setupBytes_of_seedGenCell hx)
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl ht, fun u => by simpa [ht] using ih u (h.2 u)⟩

/-- The lift of a computation with no setup call calls no cell of the seed generation. -/
theorem liftStreams_seedGen_of_noSetupCall {α : Type} {oa : OracleComp (unifSpec + HashSpec) α}
    (h : AllQueriesSatisfy oa (NoSetupCall C)) :
    IsQueryBoundP (Dkg.liftStreams (C := C) oa) (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C))
      0 :=
  liftStreams_bound (isQueryBoundP_seedGen_of_noSetupCall h)

end NoSetup

section Side

/-- No call is counted by a class with no member. -/
theorem isQueryBoundP_of_not {κ α : Type} {spec : OracleSpec κ} {p : κ → Prop} [DecidablePred p]
    (hp : ∀ t, ¬ p t) (oa : OracleComp spec α) : IsQueryBoundP oa p 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact isQueryBoundP_pure _ _ _
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl (hp t), fun u => by simpa [hp t] using ih u⟩

variable (D : Coalition C)

/-- A call of the universal forger at a cell of the seed generation, on one of the two copies of the
stream world. -/
private def UnivCounted : (UnivSpec C).Domain → Prop
  | .inl (.inl w) => WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C) w
  | .inl (.inr w) => WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C) w
  | .inr _ => False

/-- A computation of the universal forger on `dealtSide` calls the cells of the seed generation
at most as often as it calls them on its copies. -/
private theorem dealtSide_count (top : GenTree) {α : Type} (y : OracleComp (UnivSpec C) α) (n : ℕ)
    (hy : IsQueryBoundP y (UnivCounted (C := C)) n)
    (p : Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C)) :
    IsQueryBoundP ((simulateQ (dealtSide D top) y).run p)
      (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) n := by
  have h := isQueryBoundP_simulateQ_run_potential (dealtSide D top)
    (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) (UnivCounted (C := C))
    (fun _ => False) 0 (fun _ => 0) (fun t s => ?_) y n 0 p hy
    (by convert isQueryBoundP_of_not (fun _ h => h) y)
  · simpa using h
  · refine ⟨if UnivCounted (C := C) t then 1 else 0, by simp, ?_, fun _ _ => by simp⟩
    rcases t with (w | w) | x
    · change IsQueryBoundP ((StateT.lift (liftM ((unifSpec + StreamWorld HashSpec C).query w)) :
        StateT _ (OracleComp (unifSpec + StreamWorld HashSpec C)) _).run s) _ _
      simp only [StateT.run_lift]
      rw [isQueryBoundP_query_bind_iff]
      refine ⟨?_, fun _ => isQueryBoundP_pure _ _ _⟩
      by_cases hw : WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C) w
      · exact Or.inr (by simp [UnivCounted, hw])
      · exact Or.inl hw
    · change IsQueryBoundP ((StateT.lift (liftM ((unifSpec + StreamWorld HashSpec C).query w)) :
        StateT _ (OracleComp (unifSpec + StreamWorld HashSpec C)) _).run s) _ _
      simp only [StateT.run_lift]
      rw [isQueryBoundP_query_bind_iff]
      refine ⟨?_, fun _ => isQueryBoundP_pure _ _ _⟩
      by_cases hw : WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C) w
      · exact Or.inr (by simp [UnivCounted, hw])
      · exact Or.inl hw
    · have h := liftStreams_seedGen_of_noSetupCall (C := C) (dealtOperators_noSetupCall D top x s)
      rw [ite_eq_right (show ¬ UnivCounted (C := C) (Sum.inr x) from id)]
      exact h

/-- The sign requests of the universal forger call only the operators. -/
private theorem signUniv_count {σ : Type} (data : Dealt C) (s : CeremonyState C σ Unit)
    (request : Tsig.Request C) :
    IsQueryBoundP (signUniv D data s request) (UnivCounted (C := C)) 0 := by
  cases request <;> simp only [signUniv] <;> (try split_ifs) <;>
    first
    | exact isQueryBoundP_pure _ _ _
    | exact (isQueryBoundP_query_iff (spec := UnivSpec C) _ _ _).2 fun h => (h : False).elim

/-- The top requests of the universal forger call only the operators. -/
private theorem topUniv_count {σ : Type} (s : CeremonyState C σ Unit) (request : TopRequest C) :
    IsQueryBoundP (topUniv D s request) (UnivCounted (C := C)) 0 := by
  cases request <;> simp only [topUniv] <;> split_ifs <;>
    first
    | exact isQueryBoundP_pure _ _ _
    | exact (isQueryBoundP_query_iff (spec := UnivSpec C) _ _ _).2 fun h => (h : False).elim

end Side

section Ceremony

variable (aes : Aes) (D : Coalition C) [Field E] [Algebra Bit E] (K : Constants C E)
  (circuits : RowCircuits) (settings : Settings) (ceremonies : ℕ)

/-- The programs of a simulated ceremony call no cell of the seed generation before the phase. -/
private theorem forgerParties_seedGenFree (data : Dealt C) (seeds : C.Term → Seed)
    (keys : C.Party → Option (Tsig.Keys C)) (session : ℕ) (tree : Tree) :
    IsQueryBoundP (forgerParties (byteWorld aes) D K circuits settings data seeds keys session tree)
      (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) 0 := by
  unfold forgerParties
  split
  · unfold simulatedCeremonyParties
    simp only [Program.clear]
    exact isQueryBoundP_bind_zero _ _ (clearFrom_seedGenFree aes D seeds none _ _)
      fun _ => isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_pure _ _ _

/-- A simulated ceremony with a tree of the dealer draws the clear evaluation, then its programs. -/
theorem forgerParties_of_some (data : Dealt C) (seeds : C.Term → Seed)
    (keys : C.Party → Option (Tsig.Keys C)) (session : ℕ) (tree : Tree) {publicTree : GenTree}
    (hd : data.tree tree = some publicTree) :
    forgerParties (byteWorld aes) D K circuits settings data seeds keys session tree = (do
      let clear ← (treeGen (C := C) circuits settings.batchSize (gameParam D keys) tree
        (2 ^ LAYER_HEIGHT)).clear ((byteWorld aes).emulatedHash D).toHash seeds ⟨[], none⟩
      pure fun i => emulatedCeremonyParty ((byteWorld aes).emulatedHash D) K circuits settings D
        (List.zipWith (List.zipWith (· + ·)) (genLeak settings.batchSize publicTree)
          (clear.openings.map fun x : List Bit × List Bit => x.1)) session i (keys i) tree) := by
  rw [forgerParties, hd]
  rfl

-- With the clear evaluation as a variable `X`, the support step does not unfold the evaluation.
/-- Each family of simulated ceremony operators in the support uses shifts from a clear
evaluation. -/
theorem exists_shifts_of_mem_support_clear (publicTree : GenTree)
    (keys : C.Party → Option (Tsig.Keys C)) (session : ℕ) (tree : Tree)
    (X : OracleComp (unifSpec + StreamWorld HashSpec C) (ClearState GenPub))
    {parties : C.Party → PartyM (StreamWorld HashSpec C) C E RealSpec GenTree}
    (hp : parties ∈ support (do
      let clear : ClearState GenPub ← X
      pure fun i => emulatedCeremonyParty ((byteWorld aes).emulatedHash D) K circuits settings D
        (List.zipWith (List.zipWith (· + ·)) (genLeak settings.batchSize publicTree)
          (clear.openings.map fun x : List Bit × List Bit => x.1)) session i (keys i) tree)) :
    ∃ shifts, parties = fun i => emulatedCeremonyParty ((byteWorld aes).emulatedHash D) K circuits
      settings D shifts session i (keys i) tree := by
  obtain ⟨clear, rfl⟩ := exists_eq_of_mem_support_bind_pure _ _ hp
  exact ⟨_, rfl⟩

/-- An emulated operator of a ceremony calls no cell of the seed generation. -/
theorem emulatedCeremonyParty_seedGenFree (shifts : List (List Bit)) (session : ℕ) (i : C.Party)
    (keys : Option (Tsig.Keys C)) (tree : Tree) :
    IsQueryBoundP (emulatedCeremonyParty ((byteWorld aes).emulatedHash D) K circuits settings D shifts
      session i keys tree).run (PartyCounted (hs := HashSpec) (C := C) (E := E) (SeedGenCell C)) 0 := by
  rw [show (byteWorld aes).emulatedHash D = hiddenHash (romHash C aes) D from rfl]
  cases keys with
  | none => exact isQueryBoundP_pure _ _ _
  | some keys =>
    exact party_seedGenFree K settings.mode aes D (seedGenFreeSteps K settings.mode aes) _ _ _ _ _ _

/-- The honest operators of a simulated ceremony call no cell of the seed generation. -/
private theorem forgerParties_parties_seedGenFree (data : Dealt C) (seeds : C.Term → Seed)
    (keys : C.Party → Option (Tsig.Keys C)) (session : ℕ) (tree : Tree) :
    ∀ parties ∈ support (forgerParties (byteWorld aes) D K circuits settings data seeds keys session
      tree), ∀ j, IsQueryBoundP (parties j).run
        (PartyCounted (hs := HashSpec) (C := C) (E := E) (SeedGenCell C)) 0 := by
  intro parties hp j
  rcases hd : data.tree tree with _ | publicTree
  · rw [forgerParties, hd, mem_support_pure_iff] at hp
    subst hp
    exact isQueryBoundP_pure _ _ _
  · rw [forgerParties_of_some aes D K circuits settings data seeds keys session tree hd] at hp
    obtain ⟨shifts, rfl⟩ := exists_shifts_of_mem_support_clear aes D K circuits settings publicTree
      keys session tree _ hp
    exact emulatedCeremonyParty_seedGenFree aes D K circuits settings shifts session j (keys j) tree

/-- A ceremony within the limit spends at most one adversary budget for each execution round
and one for the vote. A request beyond the limit makes no call. -/
private theorem forgerCeremonyRequest_count (data : Dealt C) (seeds : C.Term → Seed)
    (keys : C.Party → Option (Tsig.Keys C)) (net : NetAdversary (StreamWorld HashSpec C) C E)
    (step : ℕ)
    (hr : ∀ state sent, IsQueryBoundP (net.round state sent)
      (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) step)
    (tree : Tree) {α : Type} (s : CeremonyState C net.State α) :
    IsQueryBoundP ((ceremonyRequest publicRoles ((byteWorld aes).emulatedHash D) circuits settings D
        ceremonies (forgerParties (byteWorld aes) D K circuits settings data seeds keys)
        noBaseMonitor.tree net tree).run s)
      (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C))
      (if s.held.kept.length < ceremonies then (baseTreeFuel C circuits settings + 1) * step
        else 0) := by
  unfold ceremonyRequest
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs
  · simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
    refine (isQueryBoundP_bind (n := 0) (m := (baseTreeFuel C circuits settings + 1) * step)
      (forgerParties_seedGenFree aes D K circuits settings data seeds keys _ _)
      fun parties hp => ?_).mono (by omega)
    refine (isQueryBoundP_bind (n := baseTreeFuel C circuits settings * step) (m := step) ?_
      fun out _ => ?_).mono (by rw [Nat.add_one_mul])
    · simpa using AnySpec.executePhase_bound_steps (WorldCounted (SeedGenCell C)) D net step hr _ _ parties (fun _ => 0)
        fun j _ => forgerParties_parties_seedGenFree aes D K circuits settings data seeds keys _ _
          parties hp j
    · refine (isQueryBoundP_bind (p := WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C))
        (n := 0) (m := step) (isQueryBoundP_pure _ _ _) fun _ _ => ?_).mono (by omega)
      refine (isQueryBoundP_bind (n := step) (m := 0) (voteRound_bound D net step hr _ _ ?_)
        fun _ _ => ?_).mono (by omega)
      · intro j hashed hj
        obtain ⟨t, -, ht⟩ := Option.bind_eq_some_iff.mp hj
        obtain ⟨keys, -, rfl⟩ := Option.map_eq_some_iff.mp ht
        exact genVote_seedGenFree aes D _ _ _
      · simp only [StateT.run_set, StateT.run_pure, pure_bind]
        exact isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_pure _ _ _

/-- Delivering the result after the simulated ceremony adds no query to a seed generation cell. -/
private theorem forgerCeremonyWith_count (data : Dealt C) (seeds : C.Term → Seed)
    (keys : C.Party → Option (Tsig.Keys C)) (net : NetAdversary (StreamWorld HashSpec C) C E)
    (step : ℕ)
    (hr : ∀ state sent, IsQueryBoundP (net.round state sent)
      (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) step)
    (tree : Tree) (s : CeremonyState C net.State Unit) :
    IsQueryBoundP ((forgerCeremonyWith circuits settings D ceremonies publicRoles
        ((byteWorld aes).emulatedHash D) (forgerParties (byteWorld aes) D K circuits settings data
          seeds keys) data net tree).run s)
      (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C))
      (if s.held.kept.length < ceremonies then (baseTreeFuel C circuits settings + 1) * step
        else 0) := by
  unfold forgerCeremonyWith
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  refine (isQueryBoundP_bind (m := 0) (forgerCeremonyRequest_count aes D K circuits settings
    ceremonies data seeds keys net step hr tree s) fun p _ => ?_).mono (by simp)
  split
  · split_ifs
    · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
      exact isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_pure _ _ _

/-- A simulated ceremony of the forger below the limit adds one kept entry, and above it keeps the
list. -/
theorem forgerCeremonyWith_kept (data : Dealt C) (seeds : C.Term → Seed)
    (keys : C.Party → Option (Tsig.Keys C)) (net : NetAdversary (StreamWorld HashSpec C) C E)
    (tree : Tree) (s : CeremonyState C net.State Unit) :
    ∀ out ∈ support ((forgerCeremonyWith circuits settings D ceremonies publicRoles
        ((byteWorld aes).emulatedHash D) (forgerParties (byteWorld aes) D K circuits settings data
          seeds keys) data net tree).run s),
      out.2.held.kept.length = if s.held.kept.length < ceremonies then s.held.kept.length + 1
        else s.held.kept.length := by
  intro out hout
  unfold forgerCeremonyWith at hout
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hout
  by_cases hc : s.held.kept.length < ceremonies
  · rw [mem_support_bind_iff] at hout
    obtain ⟨p, hp, hout⟩ := hout
    have hheld := (ceremonyRequest_kept ((byteWorld aes).emulatedHash D) circuits settings D
      ceremonies _ _ net tree s hc p hp).1
    simp only [hc, ite_true]
    split at hout
    · simp only [hc, ite_true, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
        mem_support_pure_iff] at hout
      subst hout
      simp [hheld]
    · rw [StateT.run_pure, mem_support_pure_iff] at hout
      subst hout
      simp [hheld]
  · rw [ceremonyRequest_of_not_lt publicRoles ((byteWorld aes).emulatedHash D) circuits settings D
      ceremonies _ _ net tree s hc, pure_bind] at hout
    simp only [hc, ite_false]
    split at hout
    · simp only [hc, ite_false, StateT.run_pure, mem_support_pure_iff] at hout
      subst hout
      rfl
    · rw [StateT.run_pure, mem_support_pure_iff] at hout
      subst hout
      rfl

end Ceremony

section Flat

variable (aes : Aes) (D : Coalition C) [Field E] [Algebra Bit E] (K : Constants C E)
  (circuits : RowCircuits) (settings : Settings) (ceremonies : ℕ)

/-- A call of the flat handler that is not a ceremony is a call of `univForgerImpl` on `dealtSide`.
It keeps the held state when `univForgerImpl` keeps it. -/
private theorem flatForgerImpl_side (top : GenTree) (data : Dealt C) (seeds : C.Term → Seed)
    (keys : C.Party → Option (Tsig.Keys C)) (A : DkgForger HashSpec C E) (t)
    (z : CeremonyState C A.net.State Unit × (Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C)))
    (n : ℕ)
    (hy : IsQueryBoundP ((univForgerImpl aes D K circuits settings ceremonies data seeds keys A t).run
      z.1) (UnivCounted (C := C)) n)
    (hkeep : ∀ w ∈ support ((univForgerImpl aes D K circuits settings ceremonies data seeds keys A
      t).run z.1), w.2.held = z.1.held) :
    IsQueryBoundP ((flatForgerImpl aes D K circuits settings ceremonies top data seeds keys A t).run z)
        (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) n ∧
      ∀ out ∈ support ((flatForgerImpl aes D K circuits settings ceremonies top data seeds keys A
        t).run z), out.2.1.held = z.1.held := by
  have e : (flatForgerImpl aes D K circuits settings ceremonies top data seeds keys A t).run z =
      (fun w => (w.1.1, (w.1.2, w.2))) <$> (simulateQ (dealtSide D top)
        ((univForgerImpl aes D K circuits settings ceremonies data seeds keys A t).run z.1)).run
          z.2 := rfl
  rw [e]
  refine ⟨(isQueryBoundP_map_iff _ _ _).2 (dealtSide_count D top _ n hy z.2), fun out hout => ?_⟩
  rw [support_map] at hout
  obtain ⟨w, hw, rfl⟩ := hout
  exact hkeep w.1 (mem_support_of_mem_support_simulateQ_run _ _ _ hw)

/-- The bound sums the forger's own calls and the round budgets of the remaining ceremonies
within the limit. -/
private theorem flatForger_count (top : GenTree) (data : Dealt C) (seeds : C.Term → Seed)
    (keys : C.Party → Option (Tsig.Keys C)) (A : DkgForger HashSpec C E) (step main : ℕ)
    (hr : ∀ state sent, IsQueryBoundP (A.net.round state sent) (IsNetHash HashSpec) step)
    (hmain : IsQueryBoundP A.main (IsForgerHash HashSpec C A.net.State) main)
    (z : CeremonyState C A.net.State Unit × (Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C))) :
    IsQueryBoundP ((simulateQ (flatForgerImpl aes D K circuits settings ceremonies top data seeds keys
        A) A.main).run z) (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C))
      ((ceremonies - z.1.held.kept.length) * ((baseTreeFuel C circuits settings + 1) * step) +
        main) := by
  have hround : ∀ state sent, IsQueryBoundP ((liftNet A.net).round state sent)
      (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) step :=
    fun state sent => liftStreams_netHash_bound (hr state sent)
  have h := isQueryBoundP_simulateQ_run_potential
    (flatForgerImpl aes D K circuits settings ceremonies top data seeds keys A)
    (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) (IsForgerHash HashSpec C A.net.State)
    (fun _ => False) 0
    (fun z => (ceremonies - z.1.held.kept.length) * ((baseTreeFuel C circuits settings + 1) * step))
    (fun t z => ?_) A.main main 0 z hmain (by convert isQueryBoundP_of_not (fun _ h => h) A.main)
  · simpa using h
  obtain ⟨s, p⟩ := z
  rcases t with (n | x) | ((tree | request | request) | (_ | state))
  · obtain ⟨hb, hk⟩ := flatForgerImpl_side aes D K circuits settings ceremonies top data seeds keys A
      (.inl (.inl n)) (s, p) 0 (by
        simp only [univForgerImpl, StateT.run_lift]
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl fun h => h, fun _ => isQueryBoundP_pure _ _ _⟩) (by
        intro w hw
        simp only [univForgerImpl, StateT.run_lift] at hw
        obtain ⟨_, -, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
        rw [mem_support_pure_iff] at hw
        subst hw
        rfl)
    exact ⟨0, Nat.zero_le _, hb, fun out hout => by simp [IsForgerHash, hk out hout]⟩
  · obtain ⟨hb, hk⟩ := flatForgerImpl_side aes D K circuits settings ceremonies top data seeds keys A
      (.inl (.inr x)) (s, p) 1 (by
        simp only [univForgerImpl, StateT.run_lift]
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inr Nat.one_pos, fun _ => isQueryBoundP_pure _ _ _⟩) (by
        intro w hw
        simp only [univForgerImpl, StateT.run_lift] at hw
        obtain ⟨_, -, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
        rw [mem_support_pure_iff] at hw
        subst hw
        rfl)
    exact ⟨1, by simp [IsForgerHash], hb, fun out hout => by simp [IsForgerHash, hk out hout]⟩
  · have e : (flatForgerImpl aes D K circuits settings ceremonies top data seeds keys A
        (.inr (.inl (.inl tree)))).run (s, p) =
        (fun z => (z.1, (z.2, p))) <$> (forgerCeremonyWith circuits settings D ceremonies publicRoles
          ((byteWorld aes).emulatedHash D) (forgerParties (byteWorld aes) D K circuits settings data
            seeds keys) data (liftNet A.net) tree).run s :=
      run_flatForgerImpl_ceremony aes D K circuits settings ceremonies top data seeds keys A tree s p
    rw [e]
    by_cases hc : s.held.kept.length < ceremonies
    · obtain ⟨k, hk⟩ : ∃ k, ceremonies - s.held.kept.length = k + 1 :=
        ⟨ceremonies - s.held.kept.length - 1, by omega⟩
      refine ⟨(baseTreeFuel C circuits settings + 1) * step, ?_, ?_, fun out hout => ?_⟩
      · simp only [IsForgerHash]
        generalize (baseTreeFuel C circuits settings + 1) * step = X
        rw [hk]
        exact Nat.le_add_right_of_le (Nat.le_mul_of_pos_left X (Nat.succ_pos k))
      · have hb := forgerCeremonyWith_count aes D K circuits settings ceremonies data seeds keys
          (liftNet A.net) step hround tree s
        rw [ite_eq_left hc] at hb
        exact (isQueryBoundP_map_iff _ _ _).2 hb
      · obtain ⟨w, hw, rfl⟩ := mem_support_map_peel _ _ hout
        have hlen := forgerCeremonyWith_kept aes D K circuits settings ceremonies data seeds keys
          (liftNet A.net) tree s w hw
        rw [ite_eq_left hc] at hlen
        have hk' : ceremonies - (s.held.kept.length + 1) = k := by omega
        simp only [IsForgerHash]
        rw [hlen, hk', hk]
        generalize (baseTreeFuel C circuits settings + 1) * step = X
        refine le_of_eq ?_
        rw [Nat.add_one_mul k]
        simp
    · refine ⟨0, Nat.zero_le _, ?_, fun out hout => ?_⟩
      · have hb := forgerCeremonyWith_count aes D K circuits settings ceremonies data seeds keys
          (liftNet A.net) step hround tree s
        rw [ite_eq_right hc] at hb
        exact (isQueryBoundP_map_iff _ _ _).2 hb
      · obtain ⟨w, hw, rfl⟩ := mem_support_map_peel _ _ hout
        have hlen := forgerCeremonyWith_kept aes D K circuits settings ceremonies data seeds keys
          (liftNet A.net) tree s w hw
        rw [ite_eq_right hc] at hlen
        simp only [IsForgerHash]
        rw [hlen]
        generalize (baseTreeFuel C circuits settings + 1) * step = X
        simp
  · obtain ⟨hb, hk⟩ := flatForgerImpl_side aes D K circuits settings ceremonies top data seeds keys A
      (.inr (.inl (.inr (.inl request)))) (s, p) 0 (by
        simp only [univForgerImpl, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift]
        exact isQueryBoundP_bind_zero _ _ (signUniv_count D data s request) fun _ =>
          isQueryBoundP_pure _ _ _) (by
        intro w hw
        simp only [univForgerImpl, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift] at hw
        obtain ⟨_, -, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
        rw [mem_support_pure_iff] at hw
        subst hw
        rfl)
    exact ⟨0, Nat.zero_le _, hb, fun out hout => by simp [IsForgerHash, hk out hout]⟩
  · obtain ⟨hb, hk⟩ := flatForgerImpl_side aes D K circuits settings ceremonies top data seeds keys A
      (.inr (.inl (.inr (.inr request)))) (s, p) 0 (by
        simp only [univForgerImpl, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift]
        exact isQueryBoundP_bind_zero _ _ (topUniv_count D s request) fun _ =>
          isQueryBoundP_pure _ _ _) (by
        intro w hw
        simp only [univForgerImpl, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift] at hw
        obtain ⟨_, -, hw⟩ := (mem_support_bind_iff _ _ _).1 hw
        rw [mem_support_pure_iff] at hw
        subst hw
        rfl)
    exact ⟨0, Nat.zero_le _, hb, fun out hout => by simp [IsForgerHash, hk out hout]⟩
  · obtain ⟨hb, hk⟩ := flatForgerImpl_side aes D K circuits settings ceremonies top data seeds keys A
      (.inr (.inr .read)) (s, p) 0 (by
        simp only [univForgerImpl]
        exact isQueryBoundP_pure _ _ _) (by
        intro w hw
        simp only [univForgerImpl] at hw
        subst hw
        rfl)
    exact ⟨0, Nat.zero_le _, hb, fun out hout => by simp [IsForgerHash, hk out hout]⟩
  · obtain ⟨hb, hk⟩ := flatForgerImpl_side aes D K circuits settings ceremonies top data seeds keys A
      (.inr (.inr (.write state))) (s, p) 0 (by
        simp only [univForgerImpl]
        exact isQueryBoundP_pure _ _ _) (by
        intro w hw
        simp only [univForgerImpl] at hw
        subst hw
        rfl)
    exact ⟨0, Nat.zero_le _, hb, fun out hout => by simp [IsForgerHash, hk out hout]⟩

/-- The tree requests of the universal forger call only the operators. -/
private theorem treeUniv_count : IsQueryBoundP (treeUniv (C := C)) (UnivCounted (C := C)) 0 := by
  unfold treeUniv
  exact isQueryBoundP_bind_zero _ _ (isQueryBoundP_mapM_zero (fun b : Fin (2 ^ LAYER_HEIGHT) =>
    (liftM ((UnivSpec C).query (.inr (.inl (.tree b)))) :
      OracleComp (UnivSpec C) (Option (Tsig.BottomTree × Digest)))) (fun b =>
    (isQueryBoundP_query_iff (spec := UnivSpec C) _ _ _).2 fun h => (h : False).elim) _) fun _ =>
    isQueryBoundP_pure _ _ _

/-- **The count of the universal forger** on `dealtSide`. -/
private theorem univForger_count (top : GenTree) (A : DkgForger HashSpec C E) (step main : ℕ)
    (hr : ∀ state sent, IsQueryBoundP (A.net.round state sent) (IsNetHash HashSpec) step)
    (hmain : IsQueryBoundP A.main (IsForgerHash HashSpec C A.net.State) main)
    (state : A.net.State) (keys : C.Party → Option (Tsig.Keys C)) (ok : Bool) (pub : TopPublic C)
    (p : Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C)) :
    IsQueryBoundP ((simulateQ (dealtSide D top) (univForger C aes D K circuits settings ceremonies A
        state keys ok pub)).run p) (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C))
      (ceremonies * (baseTreeFuel C circuits settings + 1) * step + main) := by
  rw [run_simulateQ_dealtSide_univForger]
  refine (isQueryBoundP_bind (n := 0)
    (m := ceremonies * (baseTreeFuel C circuits settings + 1) * step + main)
    (dealtSide_count D top _ 0 treeUniv_count p) fun z _ =>
    (isQueryBoundP_map_iff _ _ _).2 ?_).mono (Nat.zero_add _).le
  have h := flatForger_count aes D K circuits settings ceremonies top
    ⟨pub.coalition, z.1, pub.top, fun _ => ⟨0, 0⟩⟩ (gameSeeds D (committed ok keys))
    (committed ok keys) A step main hr hmain (ceremonySeedState D state keys ok (), z.2)
  simp only [ceremonySeedState, List.length_nil, Nat.sub_zero] at h
  rw [Nat.mul_assoc]
  exact h

end Flat

section Rest

variable (aes : Aes) [Field E] [Algebra Bit E] (K : Constants C E) (circuits : RowCircuits)
  (settings : Settings) (ceremonies : ℕ)

private theorem isQueryBoundP_zero_bind {κ α β : Type} {spec : OracleSpec κ} {p : κ → Prop}
    [DecidablePred p] {oa : OracleComp spec α} {ob : α → OracleComp spec β} {n : ℕ}
    (h : IsQueryBoundP oa p 0) (hk : ∀ a, IsQueryBoundP (ob a) p n) : IsQueryBoundP (oa >>= ob) p n :=
  (isQueryBoundP_bind h fun a _ => hk a).mono (Nat.zero_add _).le

/-- Only the forger and its ceremony rounds query seed generation cells in the dealt
continuation. -/
private theorem dealtStreamRestCounted : DealtStreamRestCounted aes K circuits settings ceremonies := by
  intro test htest D A step main hr hmain z
  obtain ⟨state, keys, ok⟩ := z
  unfold dealtStreamRestTest
  split_ifs
  · dsimp only
    refine isQueryBoundP_zero_bind (liftStreams_seedGen_of_noSetupCall (liftComp_noSetupCall _))
      fun fresh => ?_
    refine isQueryBoundP_zero_bind (liftStreams_seedGen_of_noSetupCall (liftComp_noSetupCall _))
      fun pairs => ?_
    refine isQueryBoundP_zero_bind (liftStreams_seedGen_of_noSetupCall (topTree_noSetupCall _ _))
      fun dealerTop => ?_
    refine isQueryBoundP_zero_bind (liftStreams_seedGen_of_noSetupCall
      (dealerTree_noSetupCall _ _ _)) fun top => ?_
    refine isQueryBoundP_zero_bind (liftStreams_seedGen_of_noSetupCall
      (corruptCoalition_noSetupCall D _)) fun corrupt => ?_
    exact (isQueryBoundP_bind (m := 0) (univForger_count aes D K circuits settings ceremonies top A
      step main hr hmain state keys ok _ _) fun _ _ =>
        liftStreams_seedGen_of_noSetupCall (htest _ _ _)).mono (Nat.add_zero _).le
  · exact isQueryBoundP_pure _ _ _

/-- The query count bounds the change in stream-world acceptance when real seed generation
replaces ideal seed generation. -/
private theorem coupleIdealIsRealStream (Th : HashInput → HashOutput) :
    CoupleIdealIsRealStream aes Th K circuits settings ceremonies :=
  coupleIdealIsRealStream_of_counted aes Th K circuits settings ceremonies
    (dealtStreamRestCounted aes K circuits settings ceremonies)

/-- The seed coupling bounds the change in dealt-game acceptance when real seed generation
replaces ideal seed generation. -/
theorem coupleIdealIsReal (Th : HashInput → HashOutput) :
    CoupleIdealIsReal aes Th K circuits settings ceremonies :=
  coupleIdealIsReal_of_stream aes Th K circuits settings ceremonies
    (coupleIdealIsRealStream aes K circuits settings ceremonies Th)

end Rest

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing
