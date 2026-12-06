module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.SeedPhaseIdeal

/-!
# The seed phase through the ideal seed phase

The real seed phase is the ideal seed phase until a call at a hidden cell, and the ideal seed phase
holds fresh hidden values.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.SeedGeneration

open ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E : Type} (aes : Aes) (Th : HashInput → HashOutput)

/-- **The private values drawn uniformly**, each entry with the law of an entry of `sampleSeeds`. -/
def samplePriv : ProbComp (SeedPriv C) := do
  let commit ← (fun s i j => Tsig.lanes4 (s i j)) <$> ($ᵗ (C.Party → C.Party → BitVec 256))
  let term ← sampleSeeds (C := C)
  let pair ← samplePairKeys (C := C)
  pure ⟨commit, term, pair⟩

/-- **Ideal seed phase**. Draw the operator parts and private values, run `seedPhaseIdealWith`
and discard the ghost views. -/
def seedPhaseIdeal (D : Coalition C) (net : NetAdversary HashSpec C E) :
    OracleComp (unifSpec + StreamWorld HashSpec C)
      (net.State × (C.Party → Option (Tsig.Keys C)) × Bool) := do
  let own ← liftComp (allParts (C := C)) _
  let priv ← liftComp (samplePriv (C := C)) _
  Prod.fst <$> seedPhaseIdealWith (hiddenHash (romHash C aes) D) D priv (liftNet net) own

variable (C) in
/-- **Ideal seed phase error**. The bound accounts for guesses of hidden cells and for two
hidden cells with the same input. -/
def seedPhaseIdealError (qPhase tail : ℕ) : ℝ :=
  (((qPhase + tail) * (C.n * C.n + seedHideCells C) : ℕ) : ℝ) / 2 ^ 256 +
    (((C.n * C.n + seedHideCells C) ^ 2 : ℕ) : ℝ) / 2 ^ 257

variable (C) (E) in
/-- **Real and ideal seed phase comparison**. Under the adversary and continuation query
budgets, the acceptance probabilities differ by at most `seedPhaseIdealError`. -/
def SeedPhaseIdealRest : Prop :=
  ∀ (D : Coalition C) (net : NetAdversary HashSpec C E) (start step tail : ℕ),
    IsQueryBoundP net.start (IsNetHash HashSpec) start →
    (∀ state sent, IsQueryBoundP (net.round state sent) (IsNetHash HashSpec) step) →
    ∀ rest : net.State × (C.Party → Option (Tsig.Keys C)) × Bool →
        OracleComp (unifSpec + StreamWorld HashSpec C) Bool,
      (∀ z, IsQueryBoundP (rest z) (WorldCounted (hs := HashSpec) (SeedGenCell C)) tail) →
        |streamAccepts (baseCache Th)
            (seedPhase (hiddenHash (romHash C aes) D) D (liftNet net) >>= rest) -
          streamAccepts (baseCache Th) (seedPhaseIdeal aes D net >>= rest)| ≤
          seedPhaseIdealError C (start + (setupRounds + 1) * step) tail

/-- The real seed phase with a rest has the acceptance of its ghost form with the parts drawn
first. -/
theorem streamAccepts_seedPhase_eager (cache : HashSpec.QueryCache)
    (hash : Hash C (OracleComp (unifSpec + StreamWorld HashSpec C))) (D : Coalition C)
    (A : NetAdversary (StreamWorld HashSpec C) C E)
    (rest : A.State × (C.Party → Option (Tsig.Keys C)) × Bool →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool) :
    streamAccepts cache (seedPhase hash D A >>= rest) =
      streamAccepts cache (liftComp allParts _ >>= fun own =>
        seedPhaseGhostWith hash D A own >>= fun r => rest r.1) := by
  have law : (simulateQ worldImpl (seedPhase hash D A >>= rest)).run' (cache, ∅) =ᵈ
      (simulateQ worldImpl (liftComp allParts _ >>= fun own =>
        seedPhaseGhostWith hash D A own >>= fun r => rest r.1)).run' (cache, ∅) := by
    rw [← seedPhaseGhost_fst hash D A, bind_map_left]
    have h := run_bind_congr_left (fun w => run_seedPhaseGhost_eager hash D A w)
      (fun r => rest r.1) (cache, ∅)
    simp only [bind_assoc] at h
    simp only [StateT.run'_eq]
    exact h.map _
  rw [streamAccepts_eq_world, streamAccepts_eq_world, law.prEvent_eq]

variable (C) (E) in
/-- **Seed phase comparison with the parts sampled first**. The real side of
`SeedPhaseIdealRest` runs the ghost seed phase on the sampled parts. -/
def SeedPhaseIdealRestEager : Prop :=
  ∀ (D : Coalition C) (net : NetAdversary HashSpec C E) (start step tail : ℕ),
    IsQueryBoundP net.start (IsNetHash HashSpec) start →
    (∀ state sent, IsQueryBoundP (net.round state sent) (IsNetHash HashSpec) step) →
    ∀ rest : net.State × (C.Party → Option (Tsig.Keys C)) × Bool →
        OracleComp (unifSpec + StreamWorld HashSpec C) Bool,
      (∀ z, IsQueryBoundP (rest z) (WorldCounted (hs := HashSpec) (SeedGenCell C)) tail) →
        |streamAccepts (baseCache Th) (liftComp allParts _ >>= fun own =>
            seedPhaseGhostWith (hiddenHash (romHash C aes) D) D (liftNet net) own >>=
              fun r => rest r.1) -
          streamAccepts (baseCache Th) (seedPhaseIdeal aes D net >>= rest)| ≤
          seedPhaseIdealError C (start + (setupRounds + 1) * step) tail

/-- `SeedPhaseIdealRest` from its form with the parts drawn first. -/
theorem seedPhaseIdealRest_of_eager (eager : SeedPhaseIdealRestEager C E aes Th) :
    SeedPhaseIdealRest C E aes Th := by
  intro D net start step tail hstart hstep rest hrest
  rw [streamAccepts_seedPhase_eager (baseCache Th) (hiddenHash (romHash C aes) D) D (liftNet net)
    rest]
  exact eager D net start step tail hstart hstep rest hrest

/-- The start cache of the game holds no cell of the seed generation. -/
theorem baseCache_seedGenCell {b : HashInput} (h : SeedGenCell C b) : baseCache Th b = none := by
  rcases h with ⟨i, j, reveal, rfl⟩ | ⟨kind, parts, rfl⟩ | ⟨keys, rfl⟩
  · exact baseCache_setupBytes Th (.commit .seedGen i j reveal)
  · exact baseCache_setupBytes (C := C) Th (.derive .seedGen kind parts)
  · exact baseCache_setupBytes (C := C) Th (.sharedKeys .seedGen keys)

/-- Coins make no call that `p` counts, when `p` counts no call of the coins. -/
private theorem liftComp_coins_bound_of {β : Type} {p : (unifSpec + StreamWorld HashSpec C).Domain → Prop}
    [DecidablePred p] (hp : ∀ t, ¬ p (Sum.inl t)) (x : ProbComp β) :
    IsQueryBoundP (liftComp x (unifSpec + StreamWorld HashSpec C)) p 0 := by
  induction x using OracleComp.inductionOn with
  | pure b =>
    rw [liftComp_pure]
    exact isQueryBoundP_pure _ _ _
  | query_bind t k ih =>
    rw [liftComp_bind, liftComp_query]
    have hq : ((OracleSpec.query t).cont <$> liftM (OracleSpec.query (OracleSpec.query t).input) :
        OracleComp (unifSpec + StreamWorld HashSpec C) _) =
        liftM (OracleSpec.query (spec := unifSpec + StreamWorld HashSpec C) (Sum.inl t)) :=
      rfl
    rw [hq, isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl (hp t), fun u => by simpa [hp t] using ih u⟩

/-- Coins before a computation add no counted call. -/
private theorem coins_bind_bound {β : Type} {p : (unifSpec + StreamWorld HashSpec C).Domain → Prop}
    [DecidablePred p] (hp : ∀ t, ¬ p (Sum.inl t)) (x : ProbComp β)
    {α : Type} (f : β → OracleComp (unifSpec + StreamWorld HashSpec C) α) {n : ℕ}
    (h : ∀ b, IsQueryBoundP (f b) p n) :
    IsQueryBoundP (liftComp x (unifSpec + StreamWorld HashSpec C) >>= f) p n :=
  (isQueryBoundP_bind (liftComp_coins_bound_of hp x) fun b _ => h b).mono (by omega)

/-- The continuation after resampling the hidden values in `z`. -/
@[irreducible] def resampleRest (D : Coalition C) {σ β : Type}
    (rest : σ × (C.Party → Option (Tsig.Keys C)) × Bool →
      OracleComp (unifSpec + StreamWorld HashSpec C) β)
    (z : σ × (C.Party → Option (Tsig.Keys C)) × Bool) : OracleComp (unifSpec + StreamWorld HashSpec C) β :=
  resampledPhase D (pure z) >>= rest

/-- The resampling of the result of a phase as a resampling after each result. -/
theorem resampledPhase_bind_eq (D : Coalition C) {σ β : Type}
    (phase : OracleComp (unifSpec + StreamWorld HashSpec C) (σ × (C.Party → Option (Tsig.Keys C)) × Bool))
    (rest : σ × (C.Party → Option (Tsig.Keys C)) × Bool →
      OracleComp (unifSpec + StreamWorld HashSpec C) β) :
    resampledPhase D phase >>= rest = phase >>= resampleRest D rest := by
  unfold resampleRest
  simp only [resampledPhase, bind_assoc, pure_bind]

/-- The resampling adds no counted call to the rest. -/
theorem resampleRest_bound (D : Coalition C) {σ : Type}
    (rest : σ × (C.Party → Option (Tsig.Keys C)) × Bool →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool)
    {p : (unifSpec + StreamWorld HashSpec C).Domain → Prop} [DecidablePred p] {n : ℕ}
    (h : ∀ y, IsQueryBoundP (rest y) p n) (hp : ∀ t, ¬ p (Sum.inl t))
    (z : σ × (C.Party → Option (Tsig.Keys C)) × Bool) :
    IsQueryBoundP (resampleRest D rest z) p n := by
  unfold resampleRest
  simp only [resampledPhase, pure_bind, bind_assoc]
  generalize (sampleSeeds (C := C)) = xs
  generalize (samplePairKeys (C := C)) = xp
  exact coins_bind_bound hp xs _ fun fresh => coins_bind_bound hp xp _ fun pairs => h _

end ThresholdLeanXmss.Dkg.SeedGeneration
