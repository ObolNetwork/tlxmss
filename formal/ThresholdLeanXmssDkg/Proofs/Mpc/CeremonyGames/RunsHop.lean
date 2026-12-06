module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.SeedPhase

/-!
# Replacing real ceremony runs

A common seed generation precedes the real and emulated games on shadow keys. Setup consistency in
Goyal and Song and the error of each ceremony bound their acceptance gap.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open ThresholdLeanXmss.Mpc (Transports)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-- Two continuations of one computation that transport equality except on a bad event of the
computation transport equality, with the probability of the bad event as one more error. -/
private theorem transports_bind_bad {α γ : Type} {ε ε' : ℝ≥0∞} (x : ProbComp α) (Bad : α → Prop)
    (f g : α → ProbComp γ) (hbad : Pr{let a ← x}[Bad a] ≤ ε)
    (h : ∀ a ∈ support x, ¬ Bad a → Transports ε' (· = ·) (f a) (g a)) :
    Transports (ε + ε') (· = ·) (x >>= f) (x >>= g) := by
  have h0 : Transports ε (fun a b => a = b ∧ a ∈ support x ∧ ¬ Bad a) x x := by
    intro p q hpq
    calc Pr{let a ← x}[p a] ≤ Pr{let a ← x}[q a ∨ Bad a] :=
          prEvent_mono_of_support x _ _ fun a ha hp => by
            by_cases hb : Bad a
            · exact Or.inr hb
            · exact Or.inl (hpq a a ⟨rfl, ha, hb⟩ hp)
      _ ≤ Pr{let a ← x}[q a] + Pr{let a ← x}[Bad a] := prEvent_or_le x q Bad
      _ ≤ Pr{let a ← x}[q a] + ε := by gcongr
  exact Mpc.transports_bind ε ε' _ _ x x f g h0 fun a b hab => by
    obtain ⟨rfl, ha, hb⟩ := hab
    exact h a ha hb

/-- The fixed emulation error of one ceremony is finite. -/
theorem MpcFamily.emulationError_ne_top [Field E] [Fintype E] [Algebra Bit E] (F : MpcFamily C) :
    MpcFamily.emulationError F E ≠ ⊤ := by
  refine ne_of_lt ((Finset.sup_lt_iff (by simp)).2 fun x _ => ?_)
  exact lt_top_iff_ne_top.2 (Program.emulationError_ne_top _)

/-- The oracles of the proof world do not depend on the instance of the decidable equality of the
hash inputs. -/
private theorem worldImpl_congr_decEq [∀ t, SampleableType (hs.Range t)] (d₁ d₂ : DecidableEq ι) :
    @worldImpl ι d₁ hs _ C = @worldImpl ι d₂ hs _ C := by
  cases Subsingleton.elim d₁ d₂
  rfl

/-- The law of the first result of a computation after `m`, as the law of the rest after each
result of `m`. -/
private theorem run'_map_bind_law [∀ t, SampleableType (hs.Range t)] {α β : Type}
    (m : OracleComp (unifSpec + StreamWorld hs C) α)
    (k : α → OracleComp (unifSpec + StreamWorld hs C) (Bool × β)) (w : World hs C) :
    (simulateQ worldImpl ((·.1) <$> (m >>= k))).run' w =
      (simulateQ worldImpl m).run w >>= fun p => (·.1) <$> law (k p.1) p.2 := by
  simp [law, StateT.run'_eq, map_bind]

section Hop

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (F : MpcFamily C)
  (mode : ReshareMode) (sessions : ℕ)

variable {F} in
variable (C) (E) in
/-- For a network adversary within the hash budget, honest keys disagree after seed generation and
its vote with probability at most `seedGenHashError`. This is the setup consistency step of Goyal
and Song, Theorem 2. The game formulation has no source. -/
def SeedPhaseConsistent : Prop :=
  ∀ (D : Coalition C) (net : NetAdversary HashSpec C E) (start step q : ℕ),
    start + (setupRounds + 1) * step ≤ q →
    IsQueryBoundP net.start (IsNetHash HashSpec) start →
    (∀ state sent, IsQueryBoundP (net.round state sent) (IsNetHash HashSpec) step) →
    Pr{let z ← (simulateQ worldImpl
        (seedPhase (hiddenHash (romHash C aes) D) D (liftNet net))).run' (baseCache Th, ∅)}[
        seedsDiffer D (committed z.2.2 z.2.1) = true] ≤ ENNReal.ofReal (seedGenHashError C q)

omit [DecidableEq E] in
/-- The hop of the runs for each step `post` that `PostLifts` allows, from the contracts of the
instructions and the consistent seeds after the seed generation. -/
theorem postRunsEmulate_of_consistent
    (input : InputContract (romHash C aes) K mode F.Pub)
    (and : AndContract (romHash C aes) K mode F.Pub)
    (out : OutContract (romHash C aes) K mode F.Pub)
    (rerand : RerandContract (romHash C aes) K mode F.Pub)
    (check : CheckContract (romHash C aes) K mode F.Pub)
    («open» : OpenContract (romHash C aes) K mode F.Pub)
    («public» : PublicContract (romHash C aes) K mode F.Pub)
    (consistent : SeedPhaseConsistent C E aes Th)
 (D : Coalition C) {X : MpcAux HashSpec F}
    (A : MpcAdversary HashSpec F E X) (q : ℕ)
    (budget : MpcHashBounded mode sessions A q)
    (post : SessionState F A.liftStreams.net.State X.liftStreams.State → F.Request →
      (C.Party → Option F.Out) →
      StateT (SessionState F A.liftStreams.net.State X.liftStreams.State)
        (OracleComp (unifSpec + StreamWorld HashSpec C)) (C.Party → Option F.Out))
    (lifts : PostLifts post) :
    |streamAccepts (baseCache Th) ((·.1) <$> postGameRun (hiddenHash (romHash C aes) D) F
        mode D sessions K A.liftStreams post) -
      streamAccepts (baseCache Th) ((·.1) <$> postShadowRunFrom (hiddenHash (romHash C aes) D)
        F mode D sessions A.liftStreams post
        (seedPhase (hiddenHash (romHash C aes) D) D A.liftStreams.net)
        (emulatedSessionParties F (hiddenHash (romHash C aes) D) K mode D))| ≤
      mpcRunsError F E sessions q := by
  obtain ⟨start, step, main, asked, answer, hsum, hstart, hstep, -, -, -⟩ := budget
  have seedBudget : start + (setupRounds + 1) * step ≤ q := by
    have h : setupRounds + 1 ≤ mpcRounds F mode sessions := by
      unfold mpcRounds
      omega
    have := Nat.mul_le_mul_right step h
    omega
  have bad := consistent D A.net start step q seedBudget hstart hstep
  have nonneg : 0 ≤ seedGenHashError C q := by
    unfold seedGenHashError
    positivity
  have finite : (sessions : ℝ≥0∞) * MpcFamily.emulationError F E ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (MpcFamily.emulationError_ne_top F)
  have hε : ENNReal.ofReal (seedGenHashError C q) +
      sessions * MpcFamily.emulationError F E ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, finite⟩
  have hεr : (ENNReal.ofReal (seedGenHashError C q) +
      sessions * MpcFamily.emulationError F E).toReal =
      mpcRunsError F E sessions q := by
    unfold mpcRunsError
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top finite, ENNReal.toReal_ofReal nonneg]
  have key : Transports (ENNReal.ofReal (seedGenHashError C q) +
      sessions * MpcFamily.emulationError F E) (· = ·)
      ((simulateQ worldImpl ((·.1) <$> postGameRun (hiddenHash (romHash C aes) D) F
        mode D sessions K A.liftStreams post)).run' (baseCache Th, ∅))
      ((simulateQ worldImpl ((·.1) <$> postShadowRunFrom (hiddenHash (romHash C aes) D)
        F mode D sessions A.liftStreams post
        (seedPhase (hiddenHash (romHash C aes) D) D A.liftStreams.net)
        (emulatedSessionParties F (hiddenHash (romHash C aes) D) K mode D))).run'
        (baseCache Th, ∅)) := by
    rw [worldImpl_congr_decEq _ fun a b => Classical.propDecidable (a = b)]
    unfold postGameRun postShadowRunFrom
    rw [run'_map_bind_law, run'_map_bind_law]
    refine transports_bind_bad _ (fun p => seedsDiffer D (committed p.1.2.2 p.1.2.1) = true) _ _
      ?_ ?_
    · rw [worldImpl_congr_decEq _ fun a b => Classical.propDecidable (a = b), StateT.run'_eq,
        prEvent_map] at bad
      exact bad
    · rintro ⟨⟨state, keys, ok⟩, w⟩ hp hb
      have differ : seedsDiffer D (committed ok keys) = false := by simpa using hb
      have empty : ∀ x, w.2 x = none := by
        have e := seedPhase_streams (romHash C aes) D A.net _ _ hp
        intro x
        rw [e]
        rfl
      have shaped : KeysShaped D (committed ok keys) := by
        refine seedPhase_shaped (romHash C aes) D A.net (state, keys, ok) ?_
        have h₁ : (state, keys, ok) ∈ support ((simulateQ
            (@worldImpl HashInput (fun a b => Classical.propDecidable (a = b)) HashSpec _ C)
            (seedPhase (hiddenHash (romHash C aes) D) D (liftNet A.net))).run' (baseCache Th, ∅)) := by
          rw [StateT.run'_eq, support_map]
          exact ⟨_, hp, rfl⟩
        exact support_simulateQ_run'_subset _ _ _ h₁
      dsimp only
      have rest := postShadowRest_transports (romHash C aes) K F mode (by convert input)
        (by convert and) (by convert out) (by convert rerand) (by convert check)
        (by convert «open») (by convert «public») (romHash_hashOnly aes) D sessions
        (noMonitor (hs := HashSpec) (F := F)) A post lifts state keys ok differ shaped w
        empty
      rw [noMonitor_liftStreams]
      exact Mpc.transports_mono le_rfl (fun a b h => by
        obtain ⟨a₀, b₀, e, rfl, rfl⟩ := h
        rw [e]) (transports_map_map rest (·.1) (·.1))
  have result := abs_sub_le_of_transports hε key
  rw [hεr] at result
  exact result

end Hop

end ThresholdLeanXmss.Mpc
