module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.CorrectWalk
public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.CorrectSeed
public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.FrontContract

/-!
# The wrong-tree flag in the ceremony game

Seed disagreement, the error of each ceremony and copy hash collisions bound the probability that
the monitor flags a wrong tree.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {E : Type}

/-- A computation accepts at most as often as its first draw gives `H`, plus `ε` and the
probability of `Q` in a second computation after each draw with no `H`, when the event after each
draw in the support with no `H` has at most `ε` plus the probability of `Q`. -/
private theorem prEvent_bind_le_add_add {α β γ : Type} (mx : ProbComp α) (f : α → ProbComp β)
    (m : α → ProbComp γ) (H : α → Prop) (q : β → Prop) (Q : γ → Prop) {ε : ℝ≥0∞}
    (h : ∀ a ∈ support mx, ¬ H a → Pr{let b ← f a}[q b] ≤ ε + Pr{let c ← m a}[Q c]) :
    Pr{let b ← mx >>= f}[q b] ≤ Pr{let a ← mx}[H a] +
      (ε + Pr{let r ← mx >>= fun a => (fun c => (a, c)) <$> m a}[¬ H r.1 ∧ Q r.2]) := by
  classical
  rw [OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_bind_eq_tsum,
    OracleComp.prEvent_eq_tsum_ite mx H]
  calc ∑' a, Pr{let z ← mx}[z = a] * Pr{let b ← f a}[q b]
      ≤ ∑' a, ((if H a then Pr{let z ← mx}[z = a] else 0) + (Pr{let z ← mx}[z = a] * ε +
          Pr{let z ← mx}[z = a] * Pr{let r ← (fun c => (a, c)) <$> m a}[¬ H r.1 ∧ Q r.2])) := by
        refine tsum_le_tsum fun a => ?_
        by_cases hs : a ∈ support mx
        · by_cases ha : H a
          · rw [ite_eq_left ha]
            exact le_trans (mul_le_of_le_one_right' (prEvent_le_one _)) le_self_add
          · rw [ite_eq_right ha, zero_add, prEvent_map, ← mul_add]
            refine mul_le_mul_right (le_trans (h a hs ha) (le_of_eq ?_)) _
            congr 1
            simp [ha]
        · rw [prEvent_eq_zero_of_not_mem_support mx hs, zero_mul]
          exact bot_le
    _ = (∑' a, if H a then Pr{let z ← mx}[z = a] else 0) + (∑' a, Pr{let z ← mx}[z = a] * ε +
          ∑' a, Pr{let z ← mx}[z = a] * Pr{let r ← (fun c => (a, c)) <$> m a}[¬ H r.1 ∧ Q r.2]) := by
        rw [tsum_add, tsum_add]
    _ = _ := by
        rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]

/-- `seedPhase_streams` for each instance of the equality of the hash inputs. -/
private theorem seedPhase_streams_decEq {ι : Type} [inst : DecidableEq ι] {hs : OracleSpec ι}
    [∀ t, SampleableType (hs.Range t)] (real : Hash C (OracleComp (unifSpec + hs)))
    (D : Coalition C) (A : NetAdversary hs C E) (w : World hs C)
    (z : (A.State × (C.Party → Option (Tsig.Keys C)) × Bool) × World hs C)
    (hz : z ∈ support ((simulateQ (worldImpl (hs := hs) (C := C))
      (seedPhase (E := E) (hiddenHash real D) D (liftNet A))).run w)) :
    z.2.2 = w.2 := by
  obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  exact seedPhase_streams real D A w z hz

/-- **The flag of `wrongTree` in the ceremony game.** The game raises the flag with probability at
most the error of the seed generation, `ε` for each ceremony below the limit, and `copyError`, a
bound of a passed seed generation and a collision of the copy hash at the end of the game with the
read. -/
private theorem mpcFaultGame_le [Field E] [Fintype E] [Algebra Bit E] (aes : Aes)
    (Th : HashInput → HashOutput) (K : Constants C E) (F : MpcFamily C) (sep : F.Separated) (mode : ReshareMode)
    (sessions : ℕ)

    (check : CheckContract (romHash C aes) K mode F.Pub)
    (Bounded : NetAdversary (StreamWorld HashSpec C) C E → Prop) (err : Sym → Instr F.Pub → ℝ≥0∞)
    (D : Coalition C) {X : MpcAux HashSpec F} (A : MpcAdversary HashSpec F E X)
    (start step q : ℕ) (hq : start + (setupRounds + 1) * step ≤ q)
    (hstart : IsQueryBoundP A.net.start (IsNetHash HashSpec) start)
    (hstep : ∀ state sent, IsQueryBoundP (A.net.round state sent) (IsNetHash HashSpec) step)
    (hA : Bounded (liftNet (C := C) A.net)) (ε : ℝ≥0∞)
    (hε : ∀ publicParam tree, Program.emulationError E
        (F.program publicParam tree) +
      Program.sumFrom err Sym.start
        (F.program publicParam tree) ≤ ε)
    (fresh : C.Term → Seed) (pairs : C.Pair → Seed) (copyError : ℝ≥0∞)
    (copy : Pr{let r ← (simulateQ worldImpl (seedPhase (hiddenHash (romHash C aes) D) D
        A.liftStreams.net)).run (baseCache Th, ∅) >>= fun p => (fun z => (p, z)) <$>
          (simulateQ worldImpl ((simulateQ (readSessionImpl (romHash C aes) K F
            mode D sessions (committed p.1.2.2 p.1.2.1) fresh pairs []
            (wrongOutput (romHash C aes).toHash D) A) A.liftStreams.main).run
            (seedGenState (F := F) D p.1.1 p.1.2.1 p.1.2.2 X.liftStreams.init))).run p.2}[
        ¬ (seedGenState (F := F) D r.1.1.1 r.1.1.2.1 r.1.1.2.2 X.liftStreams.init).flag = true ∧
          ¬ NoCopyCollision (romHash C aes) r.2.2] ≤ copyError) :
    Pr{let b ← (simulateQ worldImpl (mpcFaultGame F (hiddenHash (romHash C aes) D) K mode D sessions A.liftStreams)).run' (baseCache Th, ∅)}[b = true] ≤
      ENNReal.ofReal (seedGenHashError C q) + (sessions * ε + copyError) := by
  unfold mpcFaultGame mpcGameRun
  rw [show ∀ (m : OracleComp (unifSpec + StreamWorld HashSpec C)
        (A.liftStreams.net.State × (C.Party → Option (Tsig.Keys C)) × Bool))
        (k : A.liftStreams.net.State × (C.Party → Option (Tsig.Keys C)) × Bool →
          OracleComp (unifSpec + StreamWorld HashSpec C)
            (Bool × SessionState F A.liftStreams.net.State X.liftStreams.State)),
        (simulateQ worldImpl ((·.2.flag) <$> (m >>= k))).run' (baseCache Th, ∅) =
          (simulateQ worldImpl m).run (baseCache Th, ∅) >>= fun p =>
            (·.2.flag) <$> law (k p.1) p.2 from fun m k => by
      simp [law, StateT.run'_eq, map_bind]]
  refine le_trans (prEvent_bind_le_add_add (ε := (sessions : ℝ≥0∞) * ε) _ _
    (fun p => (simulateQ worldImpl ((simulateQ (readSessionImpl (romHash C aes) K F
      mode D sessions (committed p.1.2.2 p.1.2.1) fresh pairs []
      (wrongOutput (romHash C aes).toHash D) A) A.liftStreams.main).run
      (seedGenState (F := F) D p.1.1 p.1.2.1 p.1.2.2 X.liftStreams.init))).run p.2)
    (fun p => (seedGenState (F := F) D p.1.1 p.1.2.1 p.1.2.2 X.liftStreams.init).flag = true) _
    (fun z => ¬ NoCopyCollision (romHash C aes) z.2) fun p hp hflag => ?_) ?_
  · obtain ⟨⟨state, keys, ok⟩, w⟩ := p
    have hflag' : (seedGenState (F := F) D state keys ok X.liftStreams.init).flag = false := by
      simpa using hflag
    have hsplit : seedsDiffer D keys = false ∧ split D (committed ok keys) = false := by
      simpa [seedGenState] using hflag'
    have differ : seedsDiffer D (committed ok keys) = false := by
      cases h : seedsDiffer D (committed ok keys)
      · rfl
      · rw [seedsDiffer_of_committed D ok keys h] at hsplit
        exact absurd hsplit.1 (by simp)
    have shaped : KeysShaped D (committed ok keys) := by
      refine seedPhase_shaped (romHash C aes) D A.net (state, keys, ok) ?_
      have h₁ : (state, keys, ok) ∈ support ((simulateQ worldImpl
          (seedPhase (hiddenHash (romHash C aes) D) D (liftNet A.net))).run' (baseCache Th, ∅)) := by
        rw [StateT.run'_eq, support_map]
        exact ⟨_, hp, rfl⟩
      exact support_simulateQ_run'_subset _ _ _ h₁
    have streams := seedPhase_streams_decEq (romHash C aes) D A.net _ _ hp
    have good : CorrectGood aes Th sessions (committed ok keys) sessions
        (seedGenState (F := F) D state keys ok X.liftStreams.init, w) := by
      refine ⟨rfl, cache_le_of_mem_support _ _ _ hp, by simp [seedGenState],
        fun tree attempt _ x hx _ => ?_, fun h => absurd h (by rw [hflag']; simp)⟩
      dsimp only at streams
      rw [streams] at hx
      exact absurd hx (by simp)
    have main := realMain_flag_le aes K F sep mode check Bounded err D
      sessions A hA (committed ok keys) differ shaped fresh pairs ε (fun tree => hε _ tree)
      (seedGenState (F := F) D state keys ok X.liftStreams.init) w good
    rw [prEvent_map]
    exact le_trans (le_of_eq rfl) main
  · refine add_le_add ?_ (add_le_add le_rfl copy)
    have seed := seedFlag_le (F := F) aes Th D A.net start step q hq hstart hstep id X.liftStreams.init
    rw [StateT.run'_eq, prEvent_map] at seed
    exact seed

/-- **The copy hash in the game with the read.** For an adversary of the game with the hash budget
`q`, the seed generation passes and the rest of the game with the read ends with a collision of the
copy hash with probability at most `mpcCopyError`. -/
def HybridCopyBound [Field E] [Algebra Bit E] (aes : Aes) (Th : HashInput → HashOutput)
    (K : Constants C E) (F : MpcFamily C) (mode : ReshareMode) (sessions : ℕ) : Prop :=
  ∀ (D : Coalition C) {X : MpcAux HashSpec F} (A : MpcAdversary HashSpec F E X) (q : ℕ),
    MpcHashBounded mode sessions A q →
      ∀ (fresh : C.Term → Seed) (pairs : C.Pair → Seed),
        Pr{let r ← (simulateQ worldImpl (seedPhase (hiddenHash (romHash C aes) D) D
            A.liftStreams.net)).run (baseCache Th, ∅) >>= fun p => (fun z => (p, z)) <$>
              (simulateQ worldImpl ((simulateQ (readSessionImpl (romHash C aes) K F
                mode D sessions (committed p.1.2.2 p.1.2.1) fresh pairs []
                (wrongOutput (romHash C aes).toHash D) A) A.liftStreams.main).run
                (seedGenState (F := F) D p.1.1 p.1.2.1 p.1.2.2 X.liftStreams.init))).run p.2}[
          ¬ (seedGenState (F := F) D r.1.1.1 r.1.1.2.1 r.1.1.2.2 X.liftStreams.init).flag = true ∧
            ¬ NoCopyCollision (romHash C aes) r.2.2] ≤
          ENNReal.ofReal (mpcCopyError F sessions q)

/-- **The flag of the ceremony game.** The game raises the flag of `wrongTree` with probability at
most `seedGenHashError + sessions * MpcFamily.emulationError + mpcCopyError`. Each check is
paid one time, in the emulation error of its ceremony. -/
theorem mpcFaultGame_le_tight [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
    [SampleableType E] (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E)
    (F : MpcFamily C) (sep : F.Separated) (mode : ReshareMode) (sessions : ℕ) (hE : 2 < Fintype.card E)
    (copy : HybridCopyBound aes Th K F mode sessions)

 (D : Coalition C) {X : MpcAux HashSpec F}
    (A : MpcAdversary HashSpec F E X) (q : ℕ)
    (budget : MpcHashBounded mode sessions A q)
    (fresh : C.Term → Seed) (pairs : C.Pair → Seed) :
    Pr{let b ← (simulateQ worldImpl (mpcFaultGame F (hiddenHash (romHash C aes) D) K mode D sessions A.liftStreams)).run' (baseCache Th, ∅)}[b = true] ≤
      ENNReal.ofReal (seedGenHashError C q) +
        (sessions * MpcFamily.emulationError F E +
          ENNReal.ofReal (mpcCopyError F sessions q)) := by
  obtain ⟨start, step, main, asked, answer, hsum, hstart, hstep, -, -, -⟩ := id budget
  have seedBudget : start + (setupRounds + 1) * step ≤ q := by
    have h : setupRounds + 1 ≤ mpcRounds F mode sessions := by
      unfold mpcRounds
      omega
    have := Nat.mul_le_mul_right step h
    omega
  have hε : ∀ publicParam tree, Program.emulationError E
      (F.program publicParam tree) +
      Program.sumFrom (fun _ _ => (0 : ℝ≥0∞)) Sym.start
        (F.program publicParam tree) ≤
      MpcFamily.emulationError F E := by
    intro publicParam tree
    rw [Program.sumFrom_zero, add_zero]
    exact MpcFamily.program_emulationError_le F publicParam tree
  exact mpcFaultGame_le aes Th K F sep mode sessions
    (checkContract K (romHash C aes) hE mode) (fun _ => True) (fun _ _ => 0) D A start
    step q seedBudget hstart hstep trivial _ hε fresh pairs _ (copy D A q budget fresh pairs)

end ThresholdLeanXmss.Mpc
