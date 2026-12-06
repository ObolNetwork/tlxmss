module

public import ThresholdLeanXmssDkg.Proofs.Mpc.HiddenKeys.SeedHideReal

/-!
# Seed hiding in the ideal game

Moving the dealer's draws into the continuation lets seed resampling and the table collision
bound control the ideal guess probability.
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

variable {C : Committee} {E : Type}

section Coins

variable (aes : Aes)

/-- Coins keep the state of the world with the ghost flag. -/
private theorem simulateQ_hitImpl_liftComp (Hid : KeyName C → Prop) (val : KeyName C → Seed) {β : Type}
    (x : ProbComp β) (st : KeyState C × Bool) :
    (simulateQ (hitImpl aes Hid val) (liftComp x (unifSpec + StreamWorld HashSpec C))).run st =
      (fun b => (b, st)) <$> x := by
  induction x using OracleComp.inductionOn generalizing st with
  | pure b => simp
  | query_bind t k ih =>
    rw [liftComp_bind, simulateQ_bind, StateT.run_bind]
    simp only [ih]
    have hq : (simulateQ (hitImpl aes Hid val) (liftComp (liftM (OracleSpec.query t) : ProbComp _)
        (unifSpec + StreamWorld HashSpec C))).run st =
          (fun a => (a, st)) <$> (liftM (OracleSpec.query t) : ProbComp _) := by
      change (simulateQ (hitImpl aes Hid val)
        (liftM (OracleSpec.query (spec := unifSpec + StreamWorld HashSpec C) (.inl t)))).run st = _
      simp only [simulateQ_spec_query, hitImpl, byteKeyImpl, StateT.run_mk, StateT.run_lift,
        hitBool, Bool.or_false, bind_pure_comp, Functor.map_map]
      rfl
    rw [hq, bind_map_left, map_bind]

/-- Coins pass the calls by name unchanged. -/
private theorem simulateQ_namedImpl_liftComp {Q : Type} (cell : Seed → Q → HashInput)
    (v : KeyName C → Seed) {β : Type} (x : ProbComp β) :
    simulateQ (namedImpl (C := C) cell v) (liftComp x (NamedWorld C Q)) =
      liftComp x (unifSpec + StreamWorld HashSpec C) := by
  induction x using OracleComp.inductionOn with
  | pure b => simp
  | query_bind t k ih =>
    rw [liftComp_bind, simulateQ_bind, liftComp_bind]
    simp only [ih]
    congr 1

/-- Coins call no cell of the seed generation. -/
private theorem isQueryBoundP_liftComp_seedGen {β : Type} (x : ProbComp β) :
    IsQueryBoundP (liftComp x (unifSpec + StreamWorld HashSpec C))
      (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) 0 := by
  induction x using OracleComp.inductionOn with
  | pure b => exact isQueryBoundP_pure _ _ _
  | query_bind t k ih =>
    rw [liftComp_bind, liftComp_query]
    exact (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl id, fun u => by simpa using ih u⟩

end Coins

section Count

variable (aes : Aes) [Field E] [Algebra Bit E] (K : Constants C E) (F : MpcFamily C) (sep : F.Separated)
  (mode : ReshareMode) (sessions : ℕ)

include sep in
/-- The ideal phase bounds its calls to seed-generation cells by the budgets for ceremony
rounds, the adversary's hash queries and auxiliary answers. -/
private theorem idealMainPhase_seedGenCount (D : Coalition C) {X : MpcAux HashSpec F}
    (A : MpcAdversary HashSpec F E X) (step main asked answer : ℕ)
    (hround : ∀ state sent, IsQueryBoundP (A.net.round state sent) (IsNetHash HashSpec) step)
    (hmain : IsQueryBoundP A.main (IsMpcMainHash HashSpec F X A.net.State) main)
    (hasked : IsQueryBoundP A.main (IsMpcAuxQuery HashSpec F X A.net.State) asked)
    (hanswer : ∀ held state x, IsQueryBoundP (X.answer held state x) (IsNetHash HashSpec) answer)
    (y : (A.liftStreams.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) × (C.Term → Seed) ×
      (C.Pair → Seed)) :
    IsQueryBoundP (idealMainPhase aes K F mode sessions D A y)
      (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C))
      (sessions * (F.fuel mode + 1) * step + main + asked * answer) := by
  have e : AnySpec.PartyCounted (C := C) (E := E)
      (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) =
      PartyCounted (hs := HashSpec) (C := C) (E := E) (SeedGenCell C) :=
    funext fun t => by rcases t with (t | t) | t <;> rfl
  unfold idealMainPhase
  rw [isQueryBoundP_map_iff]
  refine AnySpec.deliveredMain_count (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C))
    (hiddenHash (romHash C aes) D) F mode D sessions _ noMonitor A.liftStreams
    (fun _ h => h) (fun session tree => ?_) (fun session tree parties hp j hj => ?_)
    (sep.vote_seedGenFree aes D) step main asked answer
    (fun state sent => liftStreams_netHash_bound (hround state sent))
    (liftStreams_mainHash_bound A hmain) (liftStreams_auxQuery_bound A hasked) _
    (fun held state x _ => liftStreams_netHash_bound (hanswer held state x))
    (fun _ _ => isQueryBoundP_pure _ _ _) (fun tree => evaluate_seedGenFree aes D _ _ tree)
  · unfold dealerSessionParties simulatedSessionParties Program.clear
    exact isQueryBoundP_bind_zero _ _ (evaluate_seedGenFree aes D _ _ _) fun _ =>
      isQueryBoundP_bind_zero _ _ (clearFrom_seedGenFree aes D _ none _ _) fun _ =>
        isQueryBoundP_pure _ _ _
  · unfold dealerSessionParties simulatedSessionParties at hp
    simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure,
      Set.mem_singleton_iff] at hp
    obtain ⟨_, -, _, -, rfl⟩ := hp
    rw [e]
    exact emulatedSessionParty_seedGenFree K aes D F mode
      (seedGenFreeSteps K mode aes) _ session j _ tree

end Count

section Dealt

variable (aes : Aes)

attribute [local irreducible] sampleSeeds samplePairKeys in
/-- If the test, names and values depend only on the first phase, the dealer's draws can move
into the continuation of the guess run. -/
private theorem prEvent_guessRun_dealt {α β : Type} (mx : OracleComp (unifSpec + StreamWorld HashSpec C) α)
    (f : α × (C.Term → Seed) × (C.Pair → Seed) → OracleComp (unifSpec + StreamWorld HashSpec C) β)
    (Hid : α → KeyName C → Prop) (valOf : α → KeyName C → Seed) (G : α → Prop) (s : KeyState C) :
    Pr{let b ← (guessRun aes (mx >>= fun x =>
        liftComp (sampleSeeds (C := C)) (unifSpec + StreamWorld HashSpec C) >>= fun t =>
        liftComp (samplePairKeys (C := C)) (unifSpec + StreamWorld HashSpec C) >>= fun pr =>
        pure (x, t, pr)) f (fun y => Hid y.1) (fun y => valOf y.1) (fun y => G y.1) s)}[b = true] =
      Pr{let b ← (guessRun aes mx (fun x =>
        liftComp (sampleSeeds (C := C)) (unifSpec + StreamWorld HashSpec C) >>= fun t =>
        liftComp (samplePairKeys (C := C)) (unifSpec + StreamWorld HashSpec C) >>= fun pr =>
        f (x, t, pr)) Hid valOf G s)}[b = true] := by
  unfold guessRun
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_byteKeyImpl_liftComp, bind_map_left,
    simulateQ_pure, StateT.run_pure, pure_bind, bind_assoc, simulateQ_hitImpl_liftComp]
  refine (EvalDistEq.bind_right _ fun z => ?_).prEvent_eq _
  by_cases hc : G z.1 ∧ ∀ n, Hid z.1 n → z.2.hash (streamCell (C := C) (valOf z.1 n)) = none
  · simp only [ite_eq_left hc, map_bind]
    rfl
  · simp only [ite_eq_right hc]
    exact (EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_const _ _).trans
      (EvalDistEq.bind_const _ _)

attribute [local irreducible] sampleSeeds samplePairKeys freshNames in
/-- The dealer's draws can move into the phase by name without changing the fresh-table hit run.
-/
private theorem prEvent_freshHitRun_dealt {α γ : Type} (mx : OracleComp (unifSpec + StreamWorld HashSpec C) α)
    (g : α × (C.Term → Seed) × (C.Pair → Seed) → OracleComp (NamedWorld C (KeyCell C)) γ)
    (s : KeyState C) :
    Pr{let b ← (freshHitRun aes (mx >>= fun x =>
        liftComp (sampleSeeds (C := C)) (unifSpec + StreamWorld HashSpec C) >>= fun t =>
        liftComp (samplePairKeys (C := C)) (unifSpec + StreamWorld HashSpec C) >>= fun pr =>
        pure (x, t, pr)) g s)}[b = true] =
      Pr{let b ← (freshHitRun aes mx (fun x =>
        liftComp (sampleSeeds (C := C)) (NamedWorld C (KeyCell C)) >>= fun t =>
        liftComp (samplePairKeys (C := C)) (NamedWorld C (KeyCell C)) >>= fun pr =>
        g (x, t, pr)) s)}[b = true] := by
  unfold freshHitRun
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_byteKeyImpl_liftComp, bind_map_left,
    simulateQ_pure, StateT.run_pure, pure_bind, bind_assoc, simulateQ_namedImpl_liftComp,
    simulateQ_hitImpl_liftComp]
  refine (EvalDistEq.bind_right _ fun z => ?_).prEvent_eq _
  refine ((EvalDistEq.bind_right _ fun t => EvalDistEq.bind_bind_swap _ _ _).trans
    (EvalDistEq.bind_bind_swap _ _ _)).trans (EvalDistEq.bind_right _ fun v => ?_)
  by_cases h1 : ∀ m ∈ (Finset.univ : Finset (KeyName C)), ∀ m' ∈ (Finset.univ : Finset (KeyName C)),
      v m = v m' → m = m'
  · by_cases h2 : ∀ m ∈ (Finset.univ : Finset (KeyName C)),
        z.2.hash (streamCell (C := C) (v m)) = none
    · simp only [ite_eq_left h1, ite_eq_left h2, map_bind]
      rfl
    · simp only [ite_eq_left h1, ite_eq_right h2]
      exact (EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_const _ _).trans
        (EvalDistEq.bind_const _ _)
  · simp only [ite_eq_right h1]
    exact (EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_const _ _).trans
      (EvalDistEq.bind_const _ _)

end Dealt

section Claim

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] (aes : Aes)
  (Th : HashInput → HashOutput) (K : Constants C E) (F : MpcFamily C) (sep : F.Separated) (mode : ReshareMode)
  (sessions : ℕ)

omit [Fintype E] [DecidableEq E] in
/-- The flag of the second phase of the ideal game with the draws of the dealer, on the keys with
an injective table `v`, is at most the flag of the ideal phase by name under `v`. -/
private theorem prEvent_idealHit_dealt_le (D : Coalition C) {X : KeyedAux HashSpec F}
    (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash))
    (pl : (A.liftStreams.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) ×
      (C.Term → Seed) × (C.Pair → Seed) → KeyName C → Seed)
    (hpl : ∀ y, Placeholders y.1.2.1 (pl y) ∧ Placeholders (dealtOf D y) (pl y))
    (x : A.liftStreams.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) (v : KeyName C → Seed)
    (hv : ∀ m ∈ (Finset.univ : Finset (KeyName C)), ∀ m' ∈ (Finset.univ : Finset (KeyName C)),
      v m = v m' → m = m') (s : KeyState C) (t : C.Term → Seed) (pr : C.Pair → Seed) :
    Pr{let w ← (simulateQ (hitImpl aes
        (fun n => Hidden D n ∧ LiveName D (committed (tableKeys D v x).2.2 (tableKeys D v x).2.1) n)
        (agreeVal D (committed (tableKeys D v x).2.2 (tableKeys D v x).2.1)))
        (idealMainPhase aes K F mode sessions D A (tableKeys D v x, t, pr))).run
          (s, false)}[w.2.2 = true] ≤
      Pr{let w ← (simulateQ (hitImpl aes (· ∈ (Finset.univ : Finset (KeyName C))) v)
        (simulateQ (namedImpl keyCell v)
          (idealKeysNamedPhase aes D Finset.univ (pl (x, t, pr)) K F mode
            sessions A x.1 (gameSeeds D (committed x.2.2 (dealtOf D (x, t, pr))))
            (gameSeeds D (committed x.2.2 (dealtOf D (x, fun T => pl (x, t, pr) (.term T),
              fun q => pl (x, t, pr) (.pair q)))))
            (dealtOf D (x, fun T => pl (x, t, pr) (.term T), fun q => pl (x, t, pr) (.pair q)))
            (dealtOf D (x, t, pr)) x.2.2))).run (s, false)}[w.2.2 = true] := by
  set p := pl (x, t, pr)
  set σ := placeMap p v Finset.univ
  have hp := hpl (x, t, pr)
  have hzero : σ zeroSeed = zeroSeed := placeMap_of_ne fun n _ => hp.1.2.1 n
  have hkeys : (fun i => (dealtOf D (x, fun T => p (.term T), fun q => p (.pair q)) i).map
      (relabelKeys σ)) = (tableKeys D v x).2.1 :=
    dealtOf_placeMap D Finset.univ p v x (fun n _ n' _ e => hp.1.1 e)
      (fun _ => Finset.mem_univ _) (fun _ => Finset.mem_univ _) fun i k hk n _ => hp.1.2.2 i k hk n
  have hdealt : dealtOf D (tableKeys D v x, t, pr) = dealtOf D (x, t, pr) := by
    funext i
    simp only [dealtOf, tableKeys, Option.map_map, Function.comp_def, hiddenKeys_hiddenKeys]
  have hheld : (fun i => (dealtOf D (x, t, pr) i).map (relabelKeys σ)) =
      dealtOf D (tableKeys D v x, t, pr) := by
    rw [hdealt]
    exact map_relabelKeys_of_fix σ _ fun i k hk =>
      ⟨fun T => placeMap_of_ne fun n _ => (hp.2.2.2 i k hk n).1 T,
        fun j => placeMap_of_ne fun n _ => (hp.2.2.2 i k hk n).2 j⟩
  have hseedsOf : ∀ held held' : C.Party → Option (Tsig.Keys C),
      (fun i => (held i).map (relabelKeys σ)) = held' →
      (fun T => σ (gameSeeds D (committed x.2.2 held) T)) = gameSeeds D (committed x.2.2 held') := by
    intro held held' h
    funext T
    rw [← h, show committed x.2.2 (fun i => (held i).map (relabelKeys σ)) =
      fun i => (committed x.2.2 held i).map (relabelKeys σ) from funext (committed_map _ _ _),
      gameSeeds_relabel σ hzero]
  exact prEvent_idealHit_le_keysNamed aes D Finset.univ p K F mode sessions A v
    (tableKeys D v x, t, pr) _ _ _ _ hzero hkeys hheld (hseedsOf _ _ hheld) (hseedsOf _ _ hkeys)
    (fun n _ => Finset.mem_univ n) (fun n hn hl => ((honestAgree_tableKeys D x v hv).2 n hn hl).symm)
    s false

include sep in
attribute [local irreducible] sampleSeeds samplePairKeys freshNames in
omit [Fintype E] [DecidableEq E] in
/-- Seed resampling bounds the ideal guess probability by the fresh-table hit probability plus
the table collision and resampling errors. -/
theorem idealGuess_le_of_resamples (err : ℕ → ℝ) (hres : SeedPhaseResamplesWith C E aes Th err) :
    C.n ≤ 32 → ∀ (D : Coalition C) (X : KeyedAux HashSpec F)
      (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash)) (q : ℕ),
      MpcHashBounded mode sessions A q →
      ∀ pl : (A.liftStreams.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) ×
          (C.Term → Seed) × (C.Pair → Seed) → KeyName C → Seed,
        (∀ y, Placeholders y.1.2.1 (pl y) ∧ Placeholders (dealtOf D y) (pl y)) →
        (Pr{let b ← guessRun aes (dealtSeedPhase aes D A.liftStreams.net)
              (idealMainPhase aes K F mode sessions D A)
              (fun y n => Hidden D n ∧ LiveName D (committed y.1.2.2 y.1.2.1) n)
              (fun y => agreeVal D (committed y.1.2.2 y.1.2.1))
              (fun y => HonestAgree D (committed y.1.2.2 y.1.2.1))
              (KeyState.init (baseCache Th))}[b = true]).toReal ≤
          (Pr{let b ← idealFreshRun aes Th K F mode sessions D A pl}[b = true]).toReal +
            (keyTableTerm C + err q) := by
  intro hn D X A q budget pl hpl
  obtain ⟨start, step, main, asked, answer, hsum, hstart, hstep, hmain, hasked, hanswer⟩ := budget
  have hq : start + (setupRounds + 1) * step +
      (sessions * (F.fuel mode + 1) * step + main + asked * answer) ≤ q := by
    have e : mpcRounds F mode sessions * step =
        (setupRounds + 1) * step + sessions * (F.fuel mode + 1) * step := by
      unfold mpcRounds
      ring
    omega
  have e0 := prEvent_guessRun_dealt aes (seedPhase (hiddenHash (romHash C aes) D) D (liftNet A.net))
    (idealMainPhase aes K F mode sessions D A)
    (fun x n => Hidden D n ∧ LiveName D (committed x.2.2 x.2.1) n)
    (fun x => agreeVal D (committed x.2.2 x.2.1)) (fun x => HonestAgree D (committed x.2.2 x.2.1))
    (KeyState.init (baseCache Th))
  have e1 := prEvent_freshHitRun_dealt aes (seedPhase (hiddenHash (romHash C aes) D) D (liftNet A.net))
    (fun y => idealKeysNamedPhase aes D Finset.univ (pl y) K F mode
      sessions A y.1.1 (gameSeeds D (committed y.1.2.2 (dealtOf D y)))
      (gameSeeds D (committed y.1.2.2 (dealtOf D (y.1, fun T => pl y (.term T),
        fun q => pl y (.pair q)))))
      (dealtOf D (y.1, fun T => pl y (.term T), fun q => pl y (.pair q))) (dealtOf D y) y.1.2.2)
    (KeyState.init (baseCache Th))
  have hT1 := guessRun_le_logRest aes Th D A.net (seedPhaseLogged aes Th D A.net)
    (fun x => liftComp (sampleSeeds (C := C)) (unifSpec + StreamWorld HashSpec C) >>= fun t =>
      liftComp (samplePairKeys (C := C)) (unifSpec + StreamWorld HashSpec C) >>= fun pr =>
      idealMainPhase aes K F mode sessions D A (x, t, pr))
    (fun x n => Hidden D n ∧ LiveName D (committed x.2.2 x.2.1) n)
    (fun x => agreeVal D (committed x.2.2 x.2.1)) (fun x => HonestAgree D (committed x.2.2 x.2.1))
  have hR := hres hn D (logNet A.net) start step _ q hq
    (logNet_start_bound A.net start hstart) (logNet_round_bound A.net step hstep)
    (logRest aes (fun x => liftComp (sampleSeeds (C := C)) (unifSpec + StreamWorld HashSpec C) >>=
        fun t => liftComp (samplePairKeys (C := C)) (unifSpec + StreamWorld HashSpec C) >>= fun pr =>
        idealMainPhase aes K F mode sessions D A (x, t, pr))
      (fun x n => Hidden D n ∧ LiveName D (committed x.2.2 x.2.1) n)
      (fun x => agreeVal D (committed x.2.2 x.2.1)) (fun x => HonestAgree D (committed x.2.2 x.2.1)))
    (isQueryBoundP_logRest aes _ _ _ _ _ fun x => by
      simpa only [zero_add] using isQueryBoundP_bind (isQueryBoundP_liftComp_seedGen _) fun t _ =>
        isQueryBoundP_bind (isQueryBoundP_liftComp_seedGen _) fun pr _ =>
          idealMainPhase_seedGenCount aes K F sep mode sessions D A step main asked answer
            hstep hmain hasked hanswer (x, t, pr))
  have hT2 := streamAccepts_resampled_le_freshHitRun aes Th D A.net (seedPhaseLogged aes Th D A.net)
    (fun x => liftComp (sampleSeeds (C := C)) (unifSpec + StreamWorld HashSpec C) >>= fun t =>
      liftComp (samplePairKeys (C := C)) (unifSpec + StreamWorld HashSpec C) >>= fun pr =>
      idealMainPhase aes K F mode sessions D A (x, t, pr))
    (fun x n => Hidden D n ∧ LiveName D (committed x.2.2 x.2.1) n)
    (fun x => agreeVal D (committed x.2.2 x.2.1)) (fun x => HonestAgree D (committed x.2.2 x.2.1))
    (fun x => liftComp (sampleSeeds (C := C)) (NamedWorld C (KeyCell C)) >>= fun t =>
      liftComp (samplePairKeys (C := C)) (NamedWorld C (KeyCell C)) >>= fun pr =>
      idealKeysNamedPhase aes D Finset.univ (pl (x, t, pr)) K F mode
        sessions A x.1 (gameSeeds D (committed x.2.2 (dealtOf D (x, t, pr))))
        (gameSeeds D (committed x.2.2 (dealtOf D (x, fun T => pl (x, t, pr) (.term T),
          fun q => pl (x, t, pr) (.pair q)))))
        (dealtOf D (x, fun T => pl (x, t, pr) (.term T), fun q => pl (x, t, pr) (.pair q)))
        (dealtOf D (x, t, pr)) x.2.2)
    (fun x v hv => ⟨(honestAgree_tableKeys D x v hv).1,
      fun n hn => (honestAgree_tableKeys D x v hv).2 n hn.1 hn.2⟩)
    (fun x v hv s => by
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_hitImpl_liftComp,
        simulateQ_namedImpl_liftComp, bind_map_left]
      refine prEvent_bind_mono_of_forall_le (m := ProbComp) _ _ _ _ _ fun t => ?_
      refine prEvent_bind_mono_of_forall_le (m := ProbComp) _ _ _ _ _ fun pr => ?_
      exact prEvent_idealHit_dealt_le aes K F mode sessions D A pl hpl x v hv s t pr)
  have h123 := (hT1.trans hR).trans (add_le_add_left hT2 (err q))
  refine (le_of_eq (congrArg ENNReal.toReal e0)).trans (h123.trans ?_)
  have h5 : (Pr{let b ← idealFreshRun aes Th K F mode sessions D A pl}[b = true]).toReal =
      _ := congrArg ENNReal.toReal e1
  have hsum : ∀ a b : ℝ, a = b → b + keyTableTerm C + err q ≤ a + (keyTableTerm C + err q) :=
    fun a b h => by rw [h]; linarith
  exact hsum _ _ h5

end Claim

end ThresholdLeanXmss.Mpc
