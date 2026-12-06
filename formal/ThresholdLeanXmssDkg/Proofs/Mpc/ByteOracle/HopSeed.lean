module

public import ThresholdLeanXmssDkg.Proofs.Mpc.ByteOracle.Hop
public import ThresholdLeanXmssDkg.Proofs.Mpc.ByteOracle.HopReach

/-!
# The hit bound of the real games from the hiding of the seed phase

`MpcSeedHides` states that after the real seed generation the values of the names can be drawn
again, for the phase by name on placeholder keys.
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

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E : Type}

/-- **Seed-hiding error**. It accounts for repeated values or parts, guesses of derivation or
digest inputs, and resampling through the ideal seed phase. -/
def seedHideError (C : Committee) (q : ℕ) : ℝ :=
  keyTableTerm C + pairPartsTerm C + termPartsTerm C + deriveGuessTerm C q + digestGuessTerm C q +
    seedRouteTightTerm C q

/-- The key-hit error is the sum of the guess, known-key and seed-hiding terms. -/
theorem keyHitError_eq (q : ℕ) :
    keyHitError C q = keyGuessTerm C q + keyKnownTerm C + seedHideError C q := by
  unfold keyHitError seedHideError
  ring

section Bound

variable (aes : Aes) {Q : Type} {cell : Seed → Q → HashInput} {names : Finset (KeyName C)}

/-- The named-hit bound allows a start test that fails only if a table value belongs to the
forbidden set. -/
theorem prEvent_namedHit_fresh_le (hc : CellTags (C := C) cell) (L : ℕ)
    (μ : ProbComp (KeyName C → Seed))
    (hμ : ∀ T : Finset Seed, Pr{let v ← μ}[∃ m ∈ names, v m ∈ T] ≤
      (L * T.card : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹)
    {β : Type} (g : OracleComp (NamedWorld C Q) β)
    (hreach : Reach (NamedIn names) (fun _ => True) g) (Fs : Finset Seed) (n : ℕ)
    (hn : IsQueryBoundP g (KeyedByte (C := C) cell Fs) n)
    (s : KeyState C) (hu : ∀ k, s.used k = none) (hb : s.bad = false) (S : Finset Seed)
    (hS : ∀ k o, s.hash (cellOf (C := C) cell k o) ≠ none → k ∈ S)
    (Fresh : (KeyName C → Seed) → Prop) [DecidablePred Fresh] (hfresh : ∀ v, ¬ Fresh v → ∃ m ∈ names, v m ∈ S) :
    Pr{let b ← μ >>= fun v => (if ∀ m ∈ names, ∀ m' ∈ names, v m = v m' → m = m' then
        (if Fresh v then (fun w => w.2.2) <$> (simulateQ (hitImpl aes (· ∈ names) v)
          (simulateQ (namedImpl cell v) g)).run (s, false) else (pure true : ProbComp Bool))
      else (pure false : ProbComp Bool))}[b = true] ≤
      (L * (S.card + Fs.card + n) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  set I := (simulateQ (sepImpl aes cell names) g).run (sepInit (Q := Q) s)
  let E : (KeyName C → Seed) → β × SepState C Q → Prop := fun v z =>
    SepBad names v z.2 ∨ ∃ m ∈ names, v m ∈ S
  have step1 : Pr{let b ← μ >>= fun v => (if ∀ m ∈ names, ∀ m' ∈ names, v m = v m' → m = m' then
        (if Fresh v then (fun w => w.2.2) <$> (simulateQ (hitImpl aes (· ∈ names) v)
          (simulateQ (namedImpl cell v) g)).run (s, false) else (pure true : ProbComp Bool))
      else (pure false : ProbComp Bool))}[b = true] ≤
      Pr{let w ← μ >>= fun v => I >>= fun z => pure (v, z)}[E w.1 w.2] := by
    refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun v => ?_
    rw [bind_pure_comp, prEvent_map]
    split_ifs with hinj hf
    · rw [prEvent_map]
      exact prEvent_namedHit_le_keys aes hc hinj g s hu hb S hS
    · rw [prEvent_eq_one_of_forall_mem_support _ _ fun z _ => Or.inr (hfresh v hf)]
      exact prEvent_le_one _
    · simp
  have step2 : Pr{let w ← μ >>= fun v => I >>= fun z => pure (v, z)}[E w.1 w.2] =
      Pr{let w ← I >>= fun z => μ >>= fun v => pure (v, z)}[E w.1 w.2] :=
    (EvalDistEq.bind_bind_swap μ I fun v z => pure (v, z)).prEvent_eq _
  refine step1.trans (step2.trans_le
    (prEvent_bind_le_of_forall_le_of_support _ _ _ fun z hz => ?_))
  obtain ⟨hout, X, hX, hmem⟩ := sepImpl_count aes names hc Fs g n hreach hn _ rfl z hz
  rw [bind_pure_comp, prEvent_map]
  have hsub : ∀ v, E v z → ∃ m ∈ names, v m ∈ S ∪ Fs ∪ X := fun v h => by
    rcases h with (h | ⟨k, hk, m, hm, e⟩) | ⟨m, hm, hmS⟩
    · rw [hout] at h
      cases h
    · refine ⟨m, hm, ?_⟩
      rcases hmem k hk with h | h | h
      · simp [sepInit] at h
      · exact e ▸ Finset.mem_union_left _ (Finset.mem_union_right _ h)
      · exact e ▸ Finset.mem_union_right _ h
    · exact ⟨m, hm, Finset.mem_union_left _ (Finset.mem_union_left _ hmS)⟩
  have hcard : (S ∪ Fs ∪ X).card ≤ S.card + Fs.card + n := by
    have h1 := Finset.card_union_le (S ∪ Fs) X
    have h2 := Finset.card_union_le S Fs
    omega
  calc Pr{let v ← μ}[E v z] ≤ Pr{let v ← μ}[∃ m ∈ names, v m ∈ S ∪ Fs ∪ X] :=
        prEvent_mono _ _ _ fun v h => hsub v h
    _ ≤ (L * (S ∪ Fs ∪ X).card : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := hμ _
    _ ≤ (L * (S.card + Fs.card + n) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
        gcongr
        exact_mod_cast hcard

end Bound

/-- **Fresh table**. Sample values for the terms and pairs with `samplePriv` and sample an
independent value for the parameter. -/
def freshNames : ProbComp (KeyName C → Seed) := do
  let priv ← samplePriv (C := C)
  let s ← seedLaw
  pure fun n => match n with
    | .parameter => s
    | .term T => priv.term T
    | .pair q => priv.pair q

/-- Each name has a uniform seed, so any fixed seed has probability equal to the reciprocal of
the seed space size. -/
private theorem prEvent_freshNames_eq_le (n : KeyName C) (y : Seed) :
    Pr{let v ← freshNames (C := C)}[v n = y] ≤ (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  unfold freshNames
  rcases n with _ | T | q
  · refine prEvent_bind_le_of_forall_le _ _ _ fun priv => ?_
    rw [bind_pure_comp, prEvent_map]
    exact prEvent_seedLaw_eq_le y
  · rw [(EvalDistEq.bind_bind_swap (samplePriv (C := C)) seedLaw _).prEvent_eq]
    refine prEvent_bind_le_of_forall_le _ _ _ fun s => ?_
    rw [bind_pure_comp, prEvent_map]
    exact prEvent_privVal_eq_const_le (List.mem_toFinset.1 (term_mem_hiddenNames T)) y
  · rw [(EvalDistEq.bind_bind_swap (samplePriv (C := C)) seedLaw _).prEvent_eq]
    refine prEvent_bind_le_of_forall_le _ _ _ fun s => ?_
    rw [bind_pure_comp, prEvent_map]
    exact prEvent_privVal_eq_const_le (List.mem_toFinset.1 (pair_mem_hiddenNames q)) y

/-- A union bound over names and target seeds gives their count product divided by the number of
possible seeds. -/
theorem prEvent_freshNames_mem_le (S : Finset Seed) :
    Pr{let v ← freshNames (C := C)}[∃ m ∈ (Finset.univ : Finset (KeyName C)), v m ∈ S] ≤
      ((Fintype.card (KeyName C)) * S.card : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  calc Pr{let v ← freshNames (C := C)}[∃ m ∈ (Finset.univ : Finset (KeyName C)), v m ∈ S]
      ≤ Pr{let v ← freshNames (C := C)}[∃ i ∈ (Finset.univ : Finset (KeyName C)) ×ˢ S,
          v i.1 = i.2] :=
        prEvent_mono _ _ _ fun v ⟨m, hm, hS⟩ =>
          ⟨(m, v m), Finset.mem_product.2 ⟨hm, hS⟩, rfl⟩
    _ ≤ ((Finset.univ : Finset (KeyName C)) ×ˢ S).card * (2 ^ 256 : ℝ≥0∞)⁻¹ :=
        prEvent_exists_finset_le_card_mul _ _ _ fun i _ => prEvent_freshNames_eq_le i.1 i.2
    _ = _ := by
        rw [Finset.card_product, Finset.card_univ]
        push_cast
        rfl

/-- Counting the parameter, terms and pairs gives the bound `hitNames C` on the number of names.
-/
theorem card_keyName_le_hitNames : Fintype.card (KeyName C) ≤ hitNames C := by
  have hsub : (Finset.univ : Finset (KeyName C)) ⊆
      insert KeyName.parameter (hiddenNames (C := C)).toFinset := fun n _ => by
    rcases n with _ | T | q
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (term_mem_hiddenNames T)
    · exact Finset.mem_insert_of_mem (pair_mem_hiddenNames q)
  calc Fintype.card (KeyName C) = (Finset.univ : Finset (KeyName C)).card := Finset.card_univ.symm
    _ ≤ (insert KeyName.parameter (hiddenNames (C := C)).toFinset).card := Finset.card_le_card hsub
    _ ≤ (hiddenNames (C := C)).toFinset.card + 1 := Finset.card_insert_le _ _
    _ ≤ (hiddenNames (C := C)).length + 1 := Nat.add_le_add_right (List.toFinset_card_le _) 1
    _ ≤ hitNames C := Nat.add_le_add_right length_hiddenNames_le 1

/-- **Fresh-table hit run**. After the byte phase, draw a table and reject repeated values.
Accept if a stream cell of a table value already has an answer. Otherwise return the named
phase's hit flag. -/
def freshHitRun (aes : Aes) {α β : Type} (mx : OracleComp (unifSpec + StreamWorld HashSpec C) α)
    (g : α → OracleComp (NamedWorld C (KeyCell C)) β) (s : KeyState C) : ProbComp Bool := do
  let z ← (simulateQ (byteKeyImpl aes) mx).run s
  let v ← freshNames (C := C)
  if ∀ m ∈ (Finset.univ : Finset (KeyName C)), ∀ m' ∈ (Finset.univ : Finset (KeyName C)),
      v m = v m' → m = m' then
    if ∀ m ∈ (Finset.univ : Finset (KeyName C)), z.2.hash (streamCell (C := C) (v m)) = none then
      (fun w => w.2.2) <$> (simulateQ (hitImpl aes (· ∈ (Finset.univ : Finset (KeyName C))) v)
        (simulateQ (namedImpl keyCell v) (g z.1))).run (z.2, false)
    else pure true
  else pure false

section Real

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (F : MpcFamily C) (keyed : F.KeyCellsFree)
  (mode : ReshareMode) (sessions : ℕ)

/-- The hit run over a fresh table of the real game by name on the placeholder keys `pl x`, with
the monitor by name `namedMonitor D p`. -/
def mpcFreshRun
    (namedMonitor : Coalition C → (KeyName C → Seed) → (C.Party → Option (Tsig.Keys C)) → F.Request →
      (C.Party → Option F.Out) → OracleComp (NamedWorld C (KeyCell C)) Bool)
    (D : Coalition C) {X : KeyedAux HashSpec F}
    (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash))
    (pl : A.liftStreams.net.State × (C.Party → Option (Tsig.Keys C)) × Bool → KeyName C → Seed) :
    ProbComp Bool :=
  freshHitRun aes (seedPhase (hiddenHash (romHash C aes) D) D A.liftStreams.net)
    (fun x => sessionNamedPhase aes D Finset.univ (pl x) K F mode
      sessions (namedMonitor D (pl x)) A x.1
      (dealtOf D (x, fun T => pl x (.term T), fun q => pl x (.pair q))) x.2.2)
    (KeyState.init (baseCache Th))

/-- **Real seed hiding**. The fresh-table hit probability for the phase on placeholders, plus
`seedHideError C q`, bounds the real guess probability with the corresponding monitor. -/
def MpcSeedHides
    (monitor : Coalition C → (C.Party → Option (Tsig.Keys C)) → F.Request →
      (C.Party → Option F.Out) → OracleComp (unifSpec + StreamWorld HashSpec C) Bool)
    (namedMonitor : Coalition C → (KeyName C → Seed) → (C.Party → Option (Tsig.Keys C)) → F.Request →
      (C.Party → Option F.Out) → OracleComp (NamedWorld C (KeyCell C)) Bool) : Prop :=
  C.n ≤ 32 → ∀ (D : Coalition C) (X : KeyedAux HashSpec F)
      (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash)) (q : ℕ),
      MpcHashBounded mode sessions A q →
      ∀ pl : A.liftStreams.net.State × (C.Party → Option (Tsig.Keys C)) × Bool → KeyName C → Seed,
        (∀ x, Placeholders x.2.1 (pl x)) →
        (Pr{let b ← guessRun aes (seedPhase (hiddenHash (romHash C aes) D) D A.liftStreams.net)
              (sessionMainPhase aes K F mode sessions D (monitor D) A)
              (fun x n => Hidden D n ∧ LiveName D (committed x.2.2 x.2.1) n)
              (fun x => agreeVal D (committed x.2.2 x.2.1))
              (fun x => HonestAgree D (committed x.2.2 x.2.1))
              (KeyState.init (baseCache Th))}[b = true]).toReal ≤
          (Pr{let b ← mpcFreshRun aes Th K F mode sessions namedMonitor
                D A pl}[b = true]).toReal + seedHideError C q

omit [Fintype E] [DecidableEq E] in
/-- Seed hiding, the named-call restriction and the budget for keyed byte calls outside the held
keys imply the real hit bound. -/
private theorem mpcHitBounded_of_seedHides
    (monitor : Coalition C → (C.Party → Option (Tsig.Keys C)) → F.Request →
      (C.Party → Option F.Out) → OracleComp (unifSpec + StreamWorld HashSpec C) Bool)
    (namedMonitor : Coalition C → (KeyName C → Seed) → (C.Party → Option (Tsig.Keys C)) → F.Request →
      (C.Party → Option F.Out) → OracleComp (NamedWorld C (KeyCell C)) Bool)
    (seed : MpcSeedHides aes Th K F mode sessions monitor namedMonitor)
    (hreach : C.n ≤ 32 → ∀ (D : Coalition C) (X : KeyedAux HashSpec F)
      (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash))
      (x : A.liftStreams.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) (p : KeyName C → Seed),
      Placeholders x.2.1 p →
      Reach (NamedIn Finset.univ) (fun _ => True)
        (sessionNamedPhase aes D Finset.univ p K F mode sessions
          (namedMonitor D p) A x.1 (dealtOf D (x, fun T => p (.term T), fun q => p (.pair q))) x.2.2))
    (hcount : ∀ (D : Coalition C) (X : KeyedAux HashSpec F)
      (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash)) (step main asked answer : ℕ),
      (∀ state sent, IsQueryBoundP (A.net.round state sent) (IsNetHash HashSpec) step) →
      IsQueryBoundP A.main (IsMpcMainHash HashSpec F (X.toAux (romHash C aes).toHash) A.net.State)
        main →
      IsQueryBoundP A.main (IsMpcAuxQuery HashSpec F (X.toAux (romHash C aes).toHash) A.net.State)
        asked →
      (∀ held state x, IsQueryBoundP ((X.toAux (romHash C aes).toHash).answer held state x)
        (IsNetHash HashSpec) answer) →
      ∀ (x : A.liftStreams.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) (p : KeyName C → Seed),
        Placeholders x.2.1 p → ∃ Fs : Finset Seed, Fs.card ≤ heldKeyCount C ∧
          IsQueryBoundP (sessionNamedPhase aes D Finset.univ p K F
            mode sessions (namedMonitor D p) A x.1
            (dealtOf D (x, fun T => p (.term T), fun q => p (.pair q))) x.2.2)
            (KeyedByte (C := C) (keyCell (C := C)) Fs)
            (sessions * (F.fuel mode + 1) * step + main + asked * answer)) :
    MpcHitBounded aes Th K F mode sessions monitor := by
  intro hn D X A q budget
  obtain ⟨pl, hpl⟩ : ∃ pl : A.liftStreams.net.State × (C.Party → Option (Tsig.Keys C)) × Bool →
      KeyName C → Seed, ∀ x, Placeholders x.2.1 (pl x) :=
    ⟨fun x => Classical.choose (exists_placeholders hn x.2.1),
      fun x => Classical.choose_spec (exists_placeholders hn x.2.1)⟩
  refine (seed hn D X A q budget pl hpl).trans ?_
  obtain ⟨start, step, main, asked, answer, hsum, hstart, hstep, hmain, hasked, hanswer⟩ := budget
  rw [keyHitError_eq]
  suffices h : (Pr{let b ← mpcFreshRun aes Th K F mode sessions namedMonitor
                    D A pl}[b = true]).toReal ≤ keyGuessTerm C q + keyKnownTerm C by
    linarith
  set n := sessions * (F.fuel mode + 1) * step + main + asked * answer
  have hnat : ∀ S Fs : Finset Seed, S.card ≤ start + (setupRounds + 1) * step →
      Fs.card ≤ heldKeyCount C →
      Fintype.card (KeyName C) * (S.card + Fs.card + n) ≤
        hitNames C * q + hitNames C * heldKeyCount C := by
    intro S Fs hS hF
    have hL : Fintype.card (KeyName C) ≤ hitNames C := card_keyName_le_hitNames
    have hq : S.card + n ≤ q := by
      have e : mpcRounds F mode sessions * step =
          (setupRounds + 1) * step + sessions * (F.fuel mode + 1) * step := by
        unfold mpcRounds
        ring
      omega
    calc Fintype.card (KeyName C) * (S.card + Fs.card + n) ≤
          hitNames C * (q + heldKeyCount C) := Nat.mul_le_mul hL (by omega)
      _ = hitNames C * q + hitNames C * heldKeyCount C := Nat.mul_add _ _ _
  have hP : Pr{let b ← mpcFreshRun aes Th K F mode sessions namedMonitor
                D A pl}[b = true] ≤
      ((hitNames C * q + hitNames C * heldKeyCount C : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
    unfold mpcFreshRun freshHitRun
    refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun z hz => ?_
    obtain ⟨hu, hb'⟩ := simulateQ_byteKeyImpl_noStream aes _ (seedPhase_noStream aes D _
      (reach_liftStreams_of (fun _ => trivial) (fun _ => trivial) _)
      fun _ _ => reach_liftStreams_of (fun _ => trivial) (fun _ => trivial) _)
      (KeyState.init (baseCache Th)) (fun _ => rfl) rfl z hz
    obtain ⟨S, hS, hcell⟩ := seedPhase_keyedCellsBound aes hn D A.net start step hstart hstep Th z hz
    obtain ⟨Fs, hF, hcnt⟩ := hcount D X A step main asked answer hstep hmain hasked hanswer z.1
      (pl z.1) (hpl z.1)
    have hμ := prEvent_freshNames_mem_le (C := C)
    have hfresh : ∀ v : KeyName C → Seed,
        ¬ (∀ m ∈ Finset.univ, z.2.hash (streamCell (C := C) (v m)) = none) → ∃ m ∈ Finset.univ, v m ∈ S :=
      fun v hv => by
        push Not at hv
        obtain ⟨m, hm, h⟩ := hv
        exact ⟨m, hm, hcell (v m) none h⟩
    have hle := prEvent_namedHit_fresh_le aes (cellTags_keyCell hn) (Fintype.card (KeyName C))
      (freshNames (C := C)) hμ _ (hreach hn D X A z.1 (pl z.1) (hpl z.1)) Fs n hcnt z.2 hu
      hb' S hcell _ hfresh
    refine hle.trans ?_
    gcongr
    exact_mod_cast hnat S Fs hS hF
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.inv_ne_top.2 (pow_ne_zero _ two_ne_zero))) hP).trans (le_of_eq ?_)
  unfold keyGuessTerm keyKnownTerm
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, ← add_div, div_eq_mul_inv]
  push_cast
  ring

include keyed in
omit [DecidableEq E] in
/-- The real hit bound applies to a monitor by name that represents the monitor under every
table and respects the stream and byte query restrictions. -/
private theorem mpcHitBounded_of_seedHides_monitor
    (monitor : Coalition C → (C.Party → Option (Tsig.Keys C)) → F.Request →
      (C.Party → Option F.Out) → OracleComp (unifSpec + StreamWorld HashSpec C) Bool)
    (namedMonitor : Coalition C → (KeyName C → Seed) → (C.Party → Option (Tsig.Keys C)) → F.Request →
      (C.Party → Option F.Out) → OracleComp (NamedWorld C (KeyCell C)) Bool)
    (seed : MpcSeedHides aes Th K F mode sessions monitor namedMonitor)
    (hmonitor : ∀ D p (v : KeyName C → Seed),
      placeMap p v Finset.univ zeroSeed = zeroSeed → ∀ keys tree outputs,
        simulateQ (namedImpl keyCell v) (namedMonitor D p keys tree outputs) =
          monitor D (fun i => (keys i).map
            (relabelKeys (placeMap p v Finset.univ))) tree outputs)
    (hmon : ∀ D Hid val keys tree outputs,
      Reach (StreamLinked Hid val) (fun _ => True) (monitor D keys tree outputs))
    (hmonByte : ∀ D p keys tree outputs, Reach (NamedByteIn (Q := KeyCell C)
      Finset.univ) (fun _ => True) (namedMonitor D p keys tree outputs))
    (hcount : ∀ (D : Coalition C) (X : KeyedAux HashSpec F)
      (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash)) (step main asked answer : ℕ),
      (∀ state sent, IsQueryBoundP (A.net.round state sent) (IsNetHash HashSpec) step) →
      IsQueryBoundP A.main (IsMpcMainHash HashSpec F (X.toAux (romHash C aes).toHash) A.net.State)
        main →
      IsQueryBoundP A.main (IsMpcAuxQuery HashSpec F (X.toAux (romHash C aes).toHash) A.net.State)
        asked →
      (∀ held state x, IsQueryBoundP ((X.toAux (romHash C aes).toHash).answer held state x)
        (IsNetHash HashSpec) answer) →
      ∀ (x : A.liftStreams.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) (p : KeyName C → Seed),
        Placeholders x.2.1 p → ∃ Fs : Finset Seed, Fs.card ≤ heldKeyCount C ∧
          IsQueryBoundP (sessionNamedPhase aes D Finset.univ p K F
            mode sessions (namedMonitor D p) A x.1
            (dealtOf D (x, fun T => p (.term T), fun q => p (.pair q))) x.2.2)
            (KeyedByte (C := C) (keyCell (C := C)) Fs)
            (sessions * (F.fuel mode + 1) * step + main + asked * answer)) :
    MpcHitBounded aes Th K F mode sessions monitor :=
  mpcHitBounded_of_seedHides aes Th K F mode sessions monitor namedMonitor seed
    (fun hn D _ A x p hpl => reach_namedIn_univ_sessionNamedPhase aes K F keyed mode
      sessions hn D p (monitor D) (namedMonitor D p) (hmonitor D p) (hmon D) (hmonByte D p) A x
      hpl)
    hcount

variable {F} in
/-- A computation whose calls reach with `P` makes only calls with `P`. -/
theorem allQueriesSatisfy_of_reach {ι : Type} {spec : OracleSpec ι} {P : ι → Prop} {α : Type}
    (oa : OracleComp spec α) (h : Reach P (fun _ => True) oa) : AllQueriesSatisfy oa P := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact allQueriesSatisfy_pure _ _
  | query_bind t k ih =>
    obtain ⟨ht, hk⟩ := h
    exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2 ht) fun u => ih u (hk u)

variable {F} in
omit [Fintype E] [DecidableEq E] in
/-- The monitor of wrong trees by name makes only byte calls by name of names of `names` off the
stream cells. -/
private theorem reach_namedByteIn_wrongOutput (D : Coalition C) (p : KeyName C → Seed)
    (names : Finset (KeyName C)) (keys : C.Party → Option (Tsig.Keys C)) (tree : F.Request)
    (outputs : C.Party → Option F.Out) :
    Reach (NamedByteIn (Q := KeyCell C) names) (fun _ => True)
      ((wrongOutput (namedHash aes D p names).toHash D) keys tree outputs) :=
  reach_bind _ _ (reach_of_allQueries _ (MpcFamily.evaluate_allQueries _ _ _
    (fun _ => allQueriesSatisfy_of_reach _ (reach_namedByteIn_liftNamed names _))
    (fun seed x => allQueriesSatisfy_of_reach _ (reach_namedByteIn_namedHash_prf aes D names p seed x))
    _ _ _)) fun _ _ => reach_pure trivial

variable {F} in
omit [Fintype E] [DecidableEq E] in
/-- Under the table `v`, the monitor of wrong trees by name is the monitor of wrong trees on the
keys after the map `p n ↦ v n`, when the map fixes `zeroSeed`. -/
theorem simulateQ_namedImpl_wrongOutput (D : Coalition C) (p v : KeyName C → Seed)
    (names : Finset (KeyName C)) (hzero : placeMap p v names zeroSeed = zeroSeed)
    (keys : C.Party → Option (Tsig.Keys C)) (tree : F.Request) (outputs : C.Party → Option F.Out) :
    simulateQ (namedImpl keyCell v) ((wrongOutput (namedHash aes D p names).toHash D) keys tree
      outputs) =
      (wrongOutput (hiddenHash (romHash C aes) D).toHash D)
        (fun i => (keys i).map (relabelKeys (placeMap p v names))) tree outputs := by
  rw [simulateQ_wrongOutput]
  have hmap : mapHash (simulateQ (namedImpl keyCell v)) (namedHash aes D p names).toHash =
      (mapDkgHash (simulateQ (namedImpl keyCell v)) (namedHash aes D p names)).toHash := rfl
  have hseeds : gameSeeds D (fun i => (keys i).map (relabelKeys (placeMap p v names))) =
      fun T => placeMap p v names (gameSeeds D keys T) :=
    funext fun T => gameSeeds_relabel _ hzero D keys T
  rw [hmap, mapDkgHash_namedHash, toHash_relabelHash]
  simp only [wrongOutput, gameParam_relabel, hseeds, MpcFamily.evaluate_relabel]

include keyed in
omit [DecidableEq E] in
/-- **The hit bound of the ceremony game** from the hiding of its seed phase and the count of the
keyed byte calls of the phase by name. -/
theorem mpcHitBounded_noMonitor_of_seedHides
    (seed : MpcSeedHides aes Th K F mode sessions (fun _ => noMonitor)
      fun _ _ => noMonitor)
    (hcount : ∀ (D : Coalition C) (X : KeyedAux HashSpec F)
      (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash)) (step main asked answer : ℕ),
      (∀ state sent, IsQueryBoundP (A.net.round state sent) (IsNetHash HashSpec) step) →
      IsQueryBoundP A.main (IsMpcMainHash HashSpec F (X.toAux (romHash C aes).toHash) A.net.State)
        main →
      IsQueryBoundP A.main (IsMpcAuxQuery HashSpec F (X.toAux (romHash C aes).toHash) A.net.State)
        asked →
      (∀ held state x, IsQueryBoundP ((X.toAux (romHash C aes).toHash).answer held state x)
        (IsNetHash HashSpec) answer) →
      ∀ (x : A.liftStreams.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) (p : KeyName C → Seed),
        Placeholders x.2.1 p → ∃ Fs : Finset Seed, Fs.card ≤ heldKeyCount C ∧
          IsQueryBoundP (sessionNamedPhase aes D Finset.univ p K F
            mode sessions noMonitor A x.1
            (dealtOf D (x, fun T => p (.term T), fun q => p (.pair q))) x.2.2)
            (KeyedByte (C := C) (keyCell (C := C)) Fs)
            (sessions * (F.fuel mode + 1) * step + main + asked * answer)) :
    MpcHitBounded aes Th K F mode sessions fun _ => noMonitor :=
  mpcHitBounded_of_seedHides_monitor aes Th K F keyed mode sessions _ _ seed
    (fun _ _ _ _ _ _ _ => by simp [noMonitor]) (fun _ _ _ _ _ _ => reach_pure trivial)
    (fun _ _ _ _ _ => reach_pure trivial) hcount

include keyed in
omit [DecidableEq E] in
/-- **The hit bound of the game of wrong trees** from the hiding of its seed phase and the count of
the keyed byte calls of the phase by name. -/
theorem mpcHitBounded_wrongOutput_of_seedHides
    (seed : MpcSeedHides aes Th K F mode sessions
      (fun D => (wrongOutput (hiddenHash (romHash C aes) D).toHash D))
      fun D p => (wrongOutput (namedHash aes D p Finset.univ).toHash D))
    (hcount : ∀ (D : Coalition C) (X : KeyedAux HashSpec F)
      (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash)) (step main asked answer : ℕ),
      (∀ state sent, IsQueryBoundP (A.net.round state sent) (IsNetHash HashSpec) step) →
      IsQueryBoundP A.main (IsMpcMainHash HashSpec F (X.toAux (romHash C aes).toHash) A.net.State)
        main →
      IsQueryBoundP A.main (IsMpcAuxQuery HashSpec F (X.toAux (romHash C aes).toHash) A.net.State)
        asked →
      (∀ held state x, IsQueryBoundP ((X.toAux (romHash C aes).toHash).answer held state x)
        (IsNetHash HashSpec) answer) →
      ∀ (x : A.liftStreams.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) (p : KeyName C → Seed),
        Placeholders x.2.1 p → ∃ Fs : Finset Seed, Fs.card ≤ heldKeyCount C ∧
          IsQueryBoundP (sessionNamedPhase aes D Finset.univ p K F
            mode sessions
            (wrongOutput (namedHash aes D p Finset.univ).toHash D) A x.1
            (dealtOf D (x, fun T => p (.term T), fun q => p (.pair q))) x.2.2)
            (KeyedByte (C := C) (keyCell (C := C)) Fs)
            (sessions * (F.fuel mode + 1) * step + main + asked * answer)) :
    MpcHitBounded aes Th K F mode sessions
      fun D => (wrongOutput (hiddenHash (romHash C aes) D).toHash D) :=
  mpcHitBounded_of_seedHides_monitor aes Th K F keyed mode sessions _ _ seed
    (fun D p v hzero => simulateQ_namedImpl_wrongOutput aes D p v _ hzero)
    (fun D => wrongOutput_streamLinked aes D) (fun D p => reach_namedByteIn_wrongOutput aes D p _)
    hcount

end Real

end ThresholdLeanXmss.Mpc
