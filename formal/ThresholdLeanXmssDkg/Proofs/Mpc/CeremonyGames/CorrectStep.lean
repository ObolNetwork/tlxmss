module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.CorrectDealer
public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.CorrectError
public import ThresholdLeanXmssDkg.Proofs.Mpc.CopyQueries.CopyMany
public import ThresholdLeanXmssDkg.Proofs.Mpc.EventProbability

/-!
# Correctness of one ceremony

From consistent keys, the real ceremony with a clear read can raise the wrong-tree flag only
within the program error or on a copy hash collision.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {E : Type}

/-- If `f a` never gives `q` for `a` in the support with no `p a`, then `mx >>= f` gives `q` at most
as often as `mx` gives `p`. -/
private theorem prEvent_bind_le_of_support_imp {α β : Type} (mx : ProbComp α) (f : α → ProbComp β)
    (p : α → Prop) (q : β → Prop) (h : ∀ a ∈ support mx, ¬ p a → ∀ z ∈ support (f a), ¬ q z) :
    Pr{let z ← mx >>= f}[q z] ≤ Pr{let z ← mx}[p z] := by
  rw [OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_eq_tsum_ite]
  refine tsum_le_tsum fun a => ?_
  by_cases hs : a ∈ support mx
  · by_cases ha : p a
    · rw [ite_eq_left ha]
      exact mul_le_of_le_one_right' (prEvent_le_one _)
    · rw [ite_eq_right ha, (prEvent_eq_zero_iff _ _).2 (h a hs ha), mul_zero]
  · rw [prEvent_eq_zero_of_not_mem_support mx hs, zero_mul]
    exact bot_le

variable {F : MpcFamily C} in
/-- The lifted monitor reads the tree of the dealer with the lifted hash. -/
theorem liftedWrongTree_eq (aes : Aes) (D : Coalition C) (keys : C.Party → Option (Tsig.Keys C))
    (tree : F.Request) (outputs : C.Party → Option F.Out) :
    Dkg.liftStreams (C := C) ((wrongOutput (romHash C aes).toHash D) keys tree outputs) =
      F.evaluate (liftedHash (C := C) aes) (gameParam D keys) (gameSeeds D keys) tree >>=
        fun reference => pure (decide (∃ i, i ∉ D.1 ∧ (outputs i).isSome ∧
          outputs i ≠ some reference)) := by
  unfold wrongOutput
  rw [show Dkg.liftStreams (C := C) (F.evaluate (romHash C aes).toHash (gameParam D keys)
      (gameSeeds D keys) tree >>= fun reference => pure (decide (∃ i, i ∉ D.1 ∧ (outputs i).isSome ∧
        outputs i ≠ some reference))) =
      Dkg.liftStreams (C := C) (F.evaluate (romHash C aes).toHash (gameParam D keys)
        (gameSeeds D keys) tree) >>= fun reference => pure (decide (∃ i, i ∉ D.1 ∧
          (outputs i).isSome ∧ outputs i ≠ some reference)) by
    simp only [Dkg.liftStreams, simulateQ_bind, simulateQ_pure]]
  have key : Dkg.liftStreams (C := C) (F.evaluate (romHash C aes).toHash (gameParam D keys)
      (gameSeeds D keys) tree) =
      F.evaluate (liftedHash (C := C) aes) (gameParam D keys) (gameSeeds D keys) tree :=
    liftStreams_evaluate aes F _ _ _
  rw [key]

variable {F : MpcFamily C} in
/-- **The steps after the phase raise no flag on outputs of the dealer.** When each honest output
is the tree of the dealer that the monitor reads, the monitor and the vote leave the flag `false`. -/
private theorem sessionVote_flag (aes : Aes) (D : Coalition C) {α : Type} (A : NetAdversary HashSpec C E)
    (tree : F.Request) (s : SessionState F (liftNet (C := C) A).State α) (hflag : s.flag = false)
    (state : (liftNet (C := C) A).State) (outputs : C.Party → Option F.Out) (w : World HashSpec C)
    (hout : ∀ p ∈ support ((simulateQ worldImpl (F.evaluate (liftedHash (C := C) aes)
        (gameParam D s.held.keys) (gameSeeds D s.held.keys) tree)).run w),
      ∀ i t, i ∉ D.1 → outputs i = some t → t = p.1) :
    ∀ z ∈ support ((simulateQ worldImpl ((sessionVote publicRoles (hiddenHash (romHash C aes) D) D
        (fun keys tree outputs => Dkg.liftStreams (C := C)
          ((wrongOutput (romHash C aes).toHash D) keys tree outputs)) (liftNet (C := C) A) tree s state outputs).run s)).run w),
      z.1.2.flag = false := by
  intro z hz
  rw [sessionVote_run] at hz
  simp only [publicRoles, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨⟨bad, w₁⟩, hbad, ⟨r, w₂⟩, hr, rfl⟩ := hz
  have hbadF : bad = false := by
    rw [liftedWrongTree_eq, simulateQ_bind, StateT.run_bind] at hbad
    simp only [simulateQ_pure, StateT.run_pure, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hbad
    obtain ⟨p, hp, hpe⟩ := hbad
    have e := congrArg Prod.fst hpe
    dsimp only at e
    rw [e, decide_eq_false_iff_not]
    rintro ⟨i, hi, hsome, hne⟩
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hsome
    exact hne (by rw [ht, hout p hp i t hi ht])
  have hrv : r ∈ support (voteRound publicRoles D (liftNet (C := C) A) state fun i =>
      (outputs i).bind fun t => (s.held.keys i).map fun keys =>
        F.runVote (hiddenHash (romHash C aes) D) keys.publicParam tree t) := by
    refine support_simulateQ_run'_subset worldImpl _ w₁ ?_
    rw [StateT.run'_eq, support_map]
    exact ⟨_, hr, rfl⟩
  have hsplit := voteRound_tree_split D (liftNet (C := C) A) state (hiddenHash (romHash C aes) D)
    s.held.keys tree outputs r hrv
  dsimp only
  rw [hflag, hbadF, hsplit]
  rfl

/-- The start cut of keys that agree with the run has the facts of correctness. -/
private theorem Run.correctFacts_startCutOf (aes : Aes) {P : Type} (R : Run C P) {seeds : C.Term → Seed}
    {keys : C.Party → Option (Tsig.Keys C)} (agree : R.KeysAgree seeds keys) {σ : Type} (state : σ)
    (w : World HashSpec C) : R.CorrectFacts (romHash C aes) [] (R.startCutOf keys state w) := by
  intro cs hcs i a ha
  have start : Settled w (R.clear (romHash C aes) ([] : Program P)) (ClearState.start R.pub) := by
    simpa [Run.clear, Program.clearFrom] using Settled.of_pure w (ClearState.start R.pub)
  obtain rfl := Settled.unique hcs start
  rw [Run.startCutOf_some agree ha]
  exact ⟨rfl, rfl⟩

/-- **The correctness of one ceremony.** In the game with the read of the clear evaluation before
the ceremony, a ceremony of `tree` on keys of a passed seed generation raises the flag of
`wrongTree` with no later collision of the copy hash with probability at most the emulation error
of `treeGen` and the errors of its steps. -/
theorem heldSession_correct [Field E] [Fintype E] [Algebra Bit E] (aes : Aes)
    (K : Constants C E) (F : MpcFamily C) (sep : F.Separated) (mode : ReshareMode)

    (check : CheckContract (romHash C aes) K mode F.Pub)
    (Bounded : NetAdversary (StreamWorld HashSpec C) C E → Prop) (err : Sym → Instr F.Pub → ℝ≥0∞)
    (D : Coalition C) (sessions : ℕ) (A : NetAdversary HashSpec C E)
    (hA : Bounded (liftNet (C := C) A)) (tree : F.Request) {α : Type}
    (s : SessionState F (liftNet (C := C) A).State α) (hlen : s.held.kept.length < sessions)
    (hflag : s.flag = false) (keys : C.Party → Option (Tsig.Keys C)) (hkeys : s.held.keys = keys)
    (differ : seedsDiffer D keys = false) (shaped : KeysShaped D keys)
    (fresh : C.Term → Seed) (pairs : C.Pair → Seed) (shifts : List (List Bit))
    (w : World HashSpec C)
    (freshW : FreshFrom (sessionRunOf F D keys fresh pairs tree
      (F.session tree (sessionAttempts tree s.held.kept)) shifts)
      (F.session tree (sessionAttempts tree s.held.kept) * labelSpace) w) :
    Pr{let z ← (simulateQ worldImpl ((sessionRunOf F D keys fresh pairs tree
          (F.session tree (sessionAttempts tree s.held.kept)) shifts).clear (romHash C aes)
          (F.program (gameParam D keys) tree)
        >>= fun _ => (sessionRequest publicRoles (hiddenHash (romHash C aes) D) mode D
          sessions (localSessionParties fun session i =>
            sessionParty F (hiddenHash (romHash C aes) D) K mode session i (keys i))
          (fun keys tree outputs => Dkg.liftStreams (C := C)
          ((wrongOutput (romHash C aes).toHash D) keys tree outputs)) (liftNet (C := C) A) tree).run s)).run w}[
        z.1.2.flag = true ∧ NoCopyCollision (romHash C aes) z.2] ≤
      Program.emulationError E (F.program (gameParam D keys) tree) +
        Program.sumFrom err Sym.start (F.program (gameParam D keys) tree) := by
  rw [simulateQ_bind, StateT.run_bind]
  refine prEvent_bind_le_of_support _ _ _ fun x hx => ?_
  obtain ⟨full, w₁⟩ := x
  have replays := replays_of_allQueries (Run.allQueries_clear (romHash C aes)
    (romHash_hashOnly aes) _ _) w _ hx
  have l₁ : w ≤ w₁ := run_support_le _ _ _ hx
  dsimp only
  rw [heldSession_run (hiddenHash (romHash C aes) D) K F mode D sessions
    (fun keys tree outputs => Dkg.liftStreams (C := C)
          ((wrongOutput (romHash C aes).toHash D) keys tree outputs)) (liftNet (C := C) A) tree s hlen w₁ keys differ shaped fresh pairs
    (full.openings.map fun o => List.zipWith (· + ·) o.1 o.2)]
  set R := sessionRunOf F D keys fresh pairs tree
    (F.session tree (sessionAttempts tree s.held.kept))
    (full.openings.map fun o => List.zipWith (· + ·) o.1 o.2) with hR
  have param := publicParam_of_keysAgree differ shaped
  refine le_trans (prEvent_bind_le_of_support_imp _ _
    (fun c => ¬ R.CorrectInv (romHash C aes) (liftNet (C := C) A).State R.program c ∧
      NoCopyCollision (romHash C aes) c.2) _ ?_) ?_
  · intro c hc hgood z hz hbad
    have hnoc : NoCopyCollision (romHash C aes) c.2 :=
      noCopyCollision_of_le aes (run_support_le _ _ _ hz).1 hbad.2
    have inv : R.CorrectInv (romHash C aes) (liftNet (C := C) A).State R.program c :=
      by_contra fun h => hgood ⟨h, hnoc⟩
    have wc : w₁ ≤ c.2 := by
      have e := sessionPhase_eq_startCutOf (hiddenHash (romHash C aes) D) K F mode R tree
        keys param rfl rfl (liftNet (C := C) A) (F.fuel mode) s.adversary w₁
      have hmem : ((c.1.1, fun i => (c.1.2 i).map F.outOf), c.2) ∈ support ((simulateQ worldImpl
          (executePhase publicRoles R.D (liftNet (C := C) A) (F.fuel mode)
            s.adversary fun i => sessionParty F (hiddenHash (romHash C aes) D) K mode
              R.session i (keys i) tree)).run w₁) := by
        rw [e, support_map]
        exact ⟨c, hc, rfl⟩
      have h := run_support_le _ _ _ hmem
      exact h
    have hout : ∀ p ∈ support ((simulateQ worldImpl (F.evaluate (liftedHash (C := C) aes)
        (gameParam D s.held.keys) (gameSeeds D s.held.keys) tree)).run c.2),
        ∀ i t, i ∉ D.1 → (c.1.2 i).map F.outOf = some t → t = p.1 := by
      intro p hp i t hi ht
      rw [hkeys] at hp
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 ht
      have facts := inv.2 full (replays.2.mono wc) i a ha
      have dealer := output_eq_of_reads F sep (liftedHash (C := C) aes) (liftedHash_lanesQ aes)
        (liftedHash_prfQ aes) (gameParam D keys) (gameSeeds D keys) (some R.emuSeeds) tree replays.2 wc hp
      have output : F.output full.pub = p.1 := dealer.2
      simp [MpcFamily.outOf, facts.2, output]
    have hf := sessionVote_flag aes D A tree s hflag c.1.1 (fun i => (c.1.2 i).map F.outOf) c.2 hout
      z hz
    rw [hbad.1] at hf
    exact Bool.noConfusion hf
  · have inv : R.CorrectInv (romHash C aes) (liftNet (C := C) A).State []
        (R.startCutOf keys s.adversary w₁) :=
      ⟨⟨_, R.rel_startCutOf (romHash C aes) keys (fun i => (keys i).map (hiddenKeys D fresh pairs i))
        (sessionRunOf_keysAgree F D keys differ shaped fresh pairs tree _ _)
        (sessionRunOf_emuKeysAgree F D keys differ shaped fresh pairs tree _ _)
        (fun i _ => by simp) s.adversary w₁ full replays.2 rfl
        (fun x hx => freshW x (replays.1 ▸ hx))⟩,
        Run.correctFacts_startCutOf aes R
          (sessionRunOf_keysAgree F D keys differ shaped fresh pairs tree _ _)
          s.adversary w₁⟩
    exact Run.correct_le_noCollision K mode aes check Bounded err R
      (sessionRunOf_proper F D keys fresh pairs tree _ _)
      (liftNet (C := C) A) ⟨A, rfl⟩ hA _ inv _ (rounds_le_baseTreeFuel F mode _ tree)

end ThresholdLeanXmss.Mpc
