module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.IdealCount

/-!
# Setup events in the forgery game

The emulated setup fixes the flags for ambiguous openings, early cells and conflicting writes
before the forger continues.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys

variable {C : Committee} {E : Type}

section Discard

/-- A suffix whose result is unused does not change an event of a lazy run. -/
theorem prEvent_run'_discard {ι σ α β γ : Type} {spec : OracleSpec ι}
    (so : QueryImpl spec (StateT σ ProbComp)) (x : OracleComp spec α)
    (k : α → OracleComp spec β) (f : α → γ) (s : σ) (p : γ → Prop) :
    Pr{let z ← (simulateQ so (x >>= fun a => k a >>= fun _ => pure (f a))).run' s}[p z] =
      Pr{let z ← (simulateQ so (f <$> x)).run' s}[p z] := by
  simp only [simulateQ_bind, simulateQ_pure, simulateQ_map, StateT.run'_eq, StateT.run_bind,
    StateT.run_map, StateT.run_pure, map_bind, map_pure, Functor.map_map]
  rw [map_eq_bind_pure_comp]
  refine prEvent_bind_congr_of_support _ _ _ fun z _ => ?_
  exact prEvent_bind_const _ _

/-- Two continuations with one event law for each value and state give one event law. -/
private theorem prEvent_run'_bind_congr {ι σ α γ : Type} {spec : OracleSpec ι}
    (so : QueryImpl spec (StateT σ ProbComp)) (y : OracleComp spec α)
    (g₁ g₂ : α → OracleComp spec γ) (s : σ) (p : γ → Prop)
    (h : ∀ a s', Pr{let z ← (simulateQ so (g₁ a)).run' s'}[p z] =
      Pr{let z ← (simulateQ so (g₂ a)).run' s'}[p z]) :
    Pr{let z ← (simulateQ so (y >>= g₁)).run' s}[p z] =
      Pr{let z ← (simulateQ so (y >>= g₂)).run' s}[p z] := by
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  refine prEvent_bind_congr_of_support _ _ _ fun z _ => ?_
  have hz := h z.1 z.2
  simp only [StateT.run'_eq, map_eq_bind_pure_comp] at hz ⊢
  exact hz

end Discard

section Setup

variable [Field E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (circuits : RowCircuits)
  (settings : Settings) (ceremonies : ℕ)

/-- The setup flags record disagreement on held keys and the emulated seed generation failures. -/
def setupFlags {σ : Type} (D : Coalition C) (pub : TopPublic C)
    (r : (Dealt C × (C.Term → Seed) × (C.Party → Option (Tsig.Keys C)) × CeremonyState C σ Unit) ×
      Bool × Bool × Bool) : CoupleFlags :=
  ⟨decide (SetupMisses D pub r.1.2.2.1), r.2.1, r.2.2.1, r.2.2.2⟩

/-- The main of `dkgReductionTopFlagsMain` up to the end of its emulated setup, with the table. -/
def dkgReductionTopSetup (D : Coalition C) (A : DkgForger HashSpec C E) (pub : TopPublic C) :
    OracleComp (TopForgerSpec C)
      (((Dealt C × (C.Term → Seed) × (C.Party → Option (Tsig.Keys C)) ×
        CeremonyState C (liftNet A.net).State Unit) × Bool × Bool × Bool) × TableState C) :=
  (do
    let bottom ← liftTable (treePhase (C := C))
    liftTable (liftSetup (forgerSetupTopFlags aes D (liftNet A.net) pub bottom))).run
      ⟨∅, ∅, ∅, [], []⟩

/-- The four flags of `dkgReductionTopFlagsMain` come from its setup, and the main of the forger
after the setup is a suffix with an unused result. -/
private theorem setupFlags_dkgReductionTopFlagsMain (D : Coalition C) (A : DkgForger HashSpec C E)
    (pub : TopPublic C) :
    Prod.snd <$> dkgReductionTopFlagsMain aes K circuits settings ceremonies D A pub =
      dkgReductionTopSetup aes D A pub >>= fun r =>
        ((simulateQ (forgerTopImpl (byteWorld aes) D K circuits settings ceremonies r.1.1.1 r.1.1.2.1
          r.1.1.2.2.1 A) A.main).run' r.1.1.2.2.2).run r.2 >>= fun _ => pure (setupFlags D pub r.1) := by
  unfold dkgReductionTopFlagsMain dkgReductionTopSetup
  simp only [StateT.run'_eq, StateT.run_bind, StateT.run_pure, map_bind, map_pure,
    setupFlags]
  refine Eq.trans ?_ (bind_assoc _ _ _).symm
  rfl

/-- A suffix of the monad of the forgery game whose result is unused does not change an event. -/
private theorem prEvent_gameM_discard {γ α β δ : Type} {σ : Type}
    (so : QueryImpl (unifSpec + HashSpec) (StateT σ ProbComp)) (c0 : GameM HashSpec C γ)
    (x : γ → GameM HashSpec C α) (k : γ → α → GameM HashSpec C β) (F : γ → α → δ)
    (st : Tsig.SignerState C) (s : σ) (p : δ → Prop) :
    Pr{let z ← ((fun w => w.1.1) <$> simulateQ so ((c0 >>= fun c => x c >>= fun r =>
        k c r >>= fun _ => pure (F c r)).run st).run).run' s}[p z] =
      Pr{let z ← ((fun w => w.1.1) <$> simulateQ so ((c0 >>= fun c => F c <$> x c).run
        st).run).run' s}[p z] := by
  simp only [← simulateQ_map, StateT.run_bind, StateT.run_map, StateT.run_pure, WriterT.run_bind, WriterT.run_map,
    WriterT.run_pure, map_bind, map_pure, Functor.map_map]
  exact prEvent_run'_bind_congr so _ _ _ s p fun a s' =>
    prEvent_run'_discard so _ _
      (fun a₁ : (α × Tsig.SignerState C) × QueryLog (Tsig.OperatorSpec C) => F a.1.1 a₁.1.1) s' p

/-- **Forgery game through emulated setup**. Return the setup flags before the forger
continues. -/
def topSetupFlagsGame (D : Coalition C) (A : DkgForger HashSpec C E) :
    OracleComp (unifSpec + HashSpec) CoupleFlags := do
  let (out, st) ← (Tsig.scheme C (Tsig.romHash C)).keyGen
  let top ← dealerTree (Tsig.romHash C) st.dealer.publicParam st.dealer.seeds .top
  let topOperators : QueryImpl (TopSessionSpec C) (GameM HashSpec C) := fun request =>
    StateT.mk fun st => liftM (topAnswer (Tsig.romHash C) D top st request)
  let run : GameM HashSpec C CoupleFlags := do
    let coalition ← corruptCoalition (Tsig.romHash C) D
    simulateQ (QueryImpl.ofLift (unifSpec + HashSpec) (GameM HashSpec C) +
        (staticOperators (Tsig.romHash C) + topOperators))
      ((fun r => setupFlags D ⟨out.publicKey, top, coalition⟩ r.1) <$>
        dkgReductionTopSetup aes D A ⟨out.publicKey, top, coalition⟩)
  let ((flags, _), _) ← (run.run st).run
  pure flags

/-- `accepts` as the event of the lazy run. -/
theorem accepts_eq_prEvent (cache : HashSpec.QueryCache) (game : OracleComp (unifSpec + HashSpec) Bool) :
    accepts cache game = (Pr{let b ← (simulateQ HashSpec.romImpl game).run' cache}[b = true]).toReal :=
  rfl

/-- A map of the value of a run of the monad of the forgery game moves into the run. -/
theorem map_run_gameM {α β : Type} (m : GameM HashSpec C α) (h : α → β) (st : Tsig.SignerState C) :
    (fun w => h w.1.1) <$> (m.run st).run = (fun w => w.1.1) <$> ((h <$> m).run st).run := by
  simp only [StateT.run_map, WriterT.run_map, Functor.map_map]

/-- Each Boolean function of the four flags has the same probability in `topForgeryGameFlags`
and in `topSetupFlagsGame`. -/
private theorem accepts_setupFlags (cache : HashSpec.QueryCache) (D : Coalition C)
    (A : DkgForger HashSpec C E) (f : CoupleFlags → Bool) :
    accepts cache ((fun z => f z.2) <$> topForgeryGameFlags aes K circuits settings ceremonies D A) =
      accepts cache (f <$> topSetupFlagsGame aes D A) := by
  rw [accepts_eq_prEvent, accepts_eq_prEvent]
  refine congrArg ENNReal.toReal ?_
  unfold topForgeryGameFlags topSetupFlagsGame
  simp only [map_bind]
  refine prEvent_run'_bind_congr _ _ _ _ cache _ fun x s₁ => ?_
  refine prEvent_run'_bind_congr _ _ _ _ s₁ _ fun top s₂ => ?_
  simp only [map_pure]
  rw [prEvent_run'_discard HashSpec.romImpl _ _
    (fun a : ((Tsig.Forgery × CoupleFlags) × Tsig.SignerState C) × QueryLog (Tsig.OperatorSpec C) =>
      f a.1.1.2) s₂ (· = true), bind_pure_comp, map_run_gameM _ f,
    map_run_gameM _ (fun z : Tsig.Forgery × CoupleFlags => f z.2)]
  generalize (QueryImpl.ofLift (unifSpec + HashSpec) (GameM HashSpec C) +
    (staticOperators (Tsig.romHash C) + (fun request =>
      StateT.mk fun st => liftM (topAnswer (Tsig.romHash C) D top st request) :
        QueryImpl (TopSessionSpec C) (GameM HashSpec C)))) = I
  simp only [map_bind, ← simulateQ_map, Functor.map_map]
  have hmain : ∀ pub, (fun z => f z.2) <$>
      dkgReductionTopFlagsMain aes K circuits settings ceremonies D A pub =
      dkgReductionTopSetup aes D A pub >>= fun r =>
        ((simulateQ (forgerTopImpl (byteWorld aes) D K circuits settings ceremonies r.1.1.1 r.1.1.2.1
          r.1.1.2.2.1 A) A.main).run' r.1.1.2.2.2).run r.2 >>= fun _ =>
            pure (f (setupFlags D pub r.1)) := fun pub => by
    rw [← Functor.map_map Prod.snd f, setupFlags_dkgReductionTopFlagsMain]
    simp only [map_bind, map_pure]
  simp only [hmain, simulateQ_bind, simulateQ_pure, simulateQ_map]
  exact prEvent_gameM_discard HashSpec.romImpl _ _ _ _ x.2 s₂ (· = true)

/-- Stopping after setup preserves the probability of two openings. -/
private theorem accepts_twoOpenings_eq (D : Coalition C) (A : DkgForger HashSpec C E) :
    accepts (baseCache Th)
        ((fun z => z.2.twoOpenings) <$> topForgeryGameFlags aes K circuits settings ceremonies D A) =
      accepts (baseCache Th) ((fun fl => fl.twoOpenings) <$> topSetupFlagsGame aes D A) :=
  accepts_setupFlags aes K circuits settings ceremonies (baseCache Th) D A fun fl => fl.twoOpenings

/-- Stopping after setup preserves the probability of an early cell. -/
private theorem accepts_early_eq (D : Coalition C) (A : DkgForger HashSpec C E) :
    accepts (baseCache Th)
        ((fun z => z.2.early) <$> topForgeryGameFlags aes K circuits settings ceremonies D A) =
      accepts (baseCache Th) ((fun fl => fl.early) <$> topSetupFlagsGame aes D A) :=
  accepts_setupFlags aes K circuits settings ceremonies (baseCache Th) D A fun fl => fl.early

/-- Stopping after setup preserves the probability of conflicting writes. -/
private theorem accepts_collide_eq (D : Coalition C) (A : DkgForger HashSpec C E) :
    accepts (baseCache Th)
        ((fun z => z.2.collide) <$> topForgeryGameFlags aes K circuits settings ceremonies D A) =
      accepts (baseCache Th) ((fun fl => fl.collide) <$> topSetupFlagsGame aes D A) :=
  accepts_setupFlags aes K circuits settings ceremonies (baseCache Th) D A fun fl => fl.collide

/-- **Late-opening bound after setup**. The game ends before the forger continues. -/
def LateOpeningSetupRare : Prop :=
  ∀ (D : Coalition C) (A : DkgForger HashSpec C E) (q : ℕ),
    DkgForgerHashBounded circuits settings ceremonies A q →
      accepts (baseCache Th) ((fun fl => fl.miss && !fl.twoOpenings && !fl.early && !fl.collide) <$>
        topSetupFlagsGame aes D A) ≤ coupleLateError D q

/-- **Early-cell bound after setup**. The game ends before the forger continues. -/
def EarlyCellSetupRare : Prop :=
  ∀ (D : Coalition C) (A : DkgForger HashSpec C E) (q : ℕ),
    DkgForgerHashBounded circuits settings ceremonies A q →
      accepts (baseCache Th) ((fun fl => fl.early) <$> topSetupFlagsGame aes D A) ≤
        coupleEarlyError D q

/-- **Conflicting-write bound after setup**. The game ends before the forger continues. -/
def CellsCollideSetupRare : Prop :=
  ∀ (D : Coalition C) (A : DkgForger HashSpec C E) (q : ℕ),
    DkgForgerHashBounded circuits settings ceremonies A q →
      accepts (baseCache Th) ((fun fl => fl.collide) <$> topSetupFlagsGame aes D A) ≤
        coupleCollideError D q

/-- The setup bound for an early cell also bounds that event in the forgery game. -/
theorem earlyCellRare_of_setup (h : EarlyCellSetupRare aes Th circuits settings ceremonies (C := C) (E := E)) :
    EarlyCellRare aes Th K circuits settings ceremonies := fun D A q hq => by
  rw [accepts_early_eq]
  exact h D A q hq

/-- The setup bound for conflicting writes also bounds that event in the forgery game. -/
theorem cellsCollideRare_of_setup
    (h : CellsCollideSetupRare aes Th circuits settings ceremonies (C := C) (E := E)) :
    CellsCollideRare aes Th K circuits settings ceremonies := fun D A q hq => by
  rw [accepts_collide_eq]
  exact h D A q hq

end Setup

section Targets

variable (C) in
/-- **Extraction error across headers**. Each query can guess one additional answer for each
compatible header beyond the first. -/
def coupleExtractTargetsError (q : ℕ) : ℝ :=
  ((q ^ 2 + 2 * q * (commitTargets C - 1) : ℕ) : ℝ) / 2 ^ 257

/-- The five errors with `coupleExtractTargetsError` add up to at most `seedCouplingError`. -/
theorem coupleErrorsTargets_le_seedCouplingError (D : Coalition C) (q : ℕ) :
    coupleHiddenError D q + (coupleExtractTargetsError C q + coupleLateError D q +
      coupleEarlyError D q + coupleCollideError D q) ≤ seedCouplingError C q := by
  obtain ⟨d, hd⟩ : ∃ d, D.1.card = d := ⟨_, rfl⟩
  have hdt : d + 1 ≤ C.t := by
    have := D.2
    have := C.one_le_t
    omega
  have hn2 : C.n = 2 * C.t - 1 := rfl
  obtain ⟨h, hn⟩ : ∃ h, C.n = d + (h + 1) := ⟨C.n - d - 1, by omega⟩
  have hsub : C.n - d = h + 1 := by omega
  have hS : 2 * (1 + termCount C + C.n ^ 2) ≤ seedGenSecrets C := by
    have h1 : termCount C ≤ C.n * termCount C := Nat.le_mul_of_pos_left _ (by omega)
    have h2 : C.n * (1 + termCount C + C.n) = C.n + C.n * termCount C + C.n ^ 2 := by ring
    unfold seedGenSecrets
    omega
  have hterms := knownTermCount_add_hiddenTermCount D
  set tc := termCount C
  set kn := knownTermCount D
  set hid := hiddenTermCount D
  set X := 1 + tc + C.n ^ 2
  have hS2 : 2 * X ^ 2 ≤ seedGenSecrets C ^ 2 := by
    have := Nat.pow_le_pow_left hS 2
    nlinarith
  -- `n / 256 ≤ h / 128`, since at least `t` operators are honest.
  have hm : 128 * (C.n / 256) ≤ h := by
    have := Nat.div_mul_le_self C.n 256
    omega
  have htargets : 2 * (commitTargets C - 1) ≤ h ^ 2 + h := by
    unfold commitTargets
    set m := C.n / 256
    have e : (m + 1) ^ 2 - 1 = m * m + 2 * m := by
      rw [show (m + 1) ^ 2 = m * m + 2 * m + 1 by ring, Nat.add_sub_cancel]
    rw [e]
    nlinarith
  have hguess : 2 * q * d + 2 * q * (commitTargets C - 1) ≤ q * (2 * d ^ 2 + h ^ 2 + 3 * h) := by
    have hdd : d ≤ d ^ 2 := by rw [sq]; exact Nat.le_mul_self d
    nlinarith
  have hnum : 2 * q * (1 + hid) + q * ((C.n - d) * (C.n - d - 1)) + X ^ 2 +
      (q ^ 2 + 2 * q * (commitTargets C - 1) + 2 * (q + C.n ^ 2) * (d * (C.n - d)) +
        2 * q * (1 + kn + d * (C.n - d)) + (X ^ 2 + 2 * q * d)) ≤
      q ^ 2 + 2 * (q + C.n ^ 2) * (1 + tc) + 2 * q * C.n ^ 2 + C.n ^ 4 + seedGenSecrets C ^ 2 := by
    rw [hsub, Nat.add_sub_cancel, ← hterms]
    have key : q ^ 2 + 2 * (q + C.n ^ 2) * (1 + (kn + hid)) + 2 * q * C.n ^ 2 + C.n ^ 4 =
        2 * q * (1 + hid) + q * ((h + 1) * h) +
          (q ^ 2 + 2 * (q + C.n ^ 2) * (d * (h + 1)) + 2 * q * (1 + kn + d * (h + 1))) +
          (2 * C.n ^ 2 * (1 + (kn + hid)) + q * (2 * d ^ 2 + h ^ 2 + 3 * h) +
            C.n ^ 2 * (d ^ 2 + (h + 1) ^ 2)) := by
      rw [hn]
      ring
    omega
  unfold coupleHiddenError coupleExtractTargetsError coupleLateError coupleEarlyError
    coupleCollideError seedCouplingError
  rw [hd]
  simp only [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast hnum

end Targets

section Repaired

variable [Field E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (circuits : RowCircuits)
  (settings : Settings) (ceremonies : ℕ)

/-- **Two-opening bound across headers**. The bound uses `coupleExtractTargetsError` to account
for every header a commitment input can name. -/
def TwoOpeningsRareTargets : Prop :=
  ∀ (D : Coalition C) (A : DkgForger HashSpec C E) (q : ℕ),
    DkgForgerHashBounded circuits settings ceremonies A q →
      accepts (baseCache Th)
          ((fun z => z.2.twoOpenings) <$> topForgeryGameFlags aes K circuits settings ceremonies D A) ≤
        coupleExtractTargetsError C q

/-- **Setup bound for two openings** across all headers that a commitment input can name. -/
def TwoOpeningsSetupRareTargets : Prop :=
  ∀ (D : Coalition C) (A : DkgForger HashSpec C E) (q : ℕ),
    DkgForgerHashBounded circuits settings ceremonies A q →
      accepts (baseCache Th) ((fun fl => fl.twoOpenings) <$> topSetupFlagsGame aes D A) ≤
        coupleExtractTargetsError C q

/-- The two-opening bound across commitment headers extends from setup to the forgery game. -/
theorem twoOpeningsRareTargets_of_setup
    (h : TwoOpeningsSetupRareTargets aes Th circuits settings ceremonies (C := C) (E := E)) :
    TwoOpeningsRareTargets aes Th K circuits settings ceremonies := fun D A q hq => by
  rw [accepts_twoOpenings_eq]
  exact h D A q hq

end Repaired

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing
