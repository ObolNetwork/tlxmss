module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Out

/-!
# The start cuts

The start cut of the real run and the start cut of the emulated run are related, when the clear
evaluation of the program reads only cached values and no stream input of the session is cached.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E : Type} {P : Type}

/-- **Start cut**. The run starts with the adversary state, the honest operators' initial states
on the given seeds, and the oracle world. -/
def Run.startCut (R : Run C P) (seeds : C.Term → Seed) {σ : Type} (state : σ) (w : World hs C) :
    Cut C P (World hs C) σ :=
  ((state, fun i => if i ∈ R.D.1 then none else
    some (ExecState.start (contextOf i (keysOn R.param seeds R.dealing.pair i)) R.pub R.session)), w)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The states of a start cut. -/
theorem Run.startCut_some {R : Run C P} {seeds : C.Term → Seed} {σ : Type} {state : σ}
    {w : World hs C} {i : C.Party} {a : ExecState C P}
    (h : (R.startCut seeds state w).1.2 i = some a) :
    a = ExecState.start (contextOf i (keysOn R.param seeds R.dealing.pair i)) R.pub R.session := by
  by_cases hi : i ∈ R.D.1
  · simp [Run.startCut, hi] at h
  · simpa [Run.startCut, hi, eq_comm] using h

/-- Each honest operator with keys has the public parameter, term seeds and pair keys of the
run. -/
def Run.KeysAgree (R : Run C P) (seeds : C.Term → Seed) (keys : C.Party → Option (Tsig.Keys C)) :
    Prop :=
  ∀ i k, i ∉ R.D.1 → keys i = some k → k = keysOn R.param seeds R.dealing.pair i

/-- Each honest operator with keys has the public parameter, term seeds and pair keys of the
emulated run. -/
def Run.EmuKeysAgree (R : Run C P) (keys : C.Party → Option (Tsig.Keys C)) : Prop :=
  ∀ i k, i ∉ R.D.1 → keys i = some k → k = keysOn R.param R.emuSeeds R.emuPairs i

/-- The cut at the start of a run where operator `i` has the keys `keys i`. An honest operator with
no keys has no state. -/
def Run.startCutOf (R : Run C P) (keys : C.Party → Option (Tsig.Keys C)) {σ : Type} (state : σ)
    (w : World hs C) : Cut C P (World hs C) σ :=
  ((state, fun i => if i ∈ R.D.1 then none else
    (keys i).map fun k => ExecState.start (contextOf i k) R.pub R.session), w)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The start cut on the seeds `seeds` is the start cut of the keys on these seeds. -/
theorem Run.startCut_eq (R : Run C P) (seeds : C.Term → Seed) {σ : Type} (state : σ)
    (w : World hs C) :
    R.startCut seeds state w =
      R.startCutOf (fun i => some (keysOn R.param seeds R.dealing.pair i)) state w := rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The states of a start cut of keys that agree with the run. -/
theorem Run.startCutOf_some {R : Run C P} {seeds : C.Term → Seed}
    {keys : C.Party → Option (Tsig.Keys C)} (agree : R.KeysAgree seeds keys) {σ : Type} {state : σ}
    {w : World hs C} {i : C.Party} {a : ExecState C P}
    (h : (R.startCutOf keys state w).1.2 i = some a) :
    a = ExecState.start (contextOf i (keysOn R.param seeds R.dealing.pair i)) R.pub R.session := by
  by_cases hi : i ∈ R.D.1
  · simp [Run.startCutOf, hi] at h
  · simp only [Run.startCutOf, hi, ite_false] at h
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [agree i k hi hk]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The states of a start cut of keys that agree with the emulated run. -/
private theorem Run.emuStartCutOf_some {R : Run C P} {keys : C.Party → Option (Tsig.Keys C)}
    (agree : R.EmuKeysAgree keys) {σ : Type} {state : σ} {w : World hs C} {i : C.Party}
    {a : ExecState C P} (h : (R.startCutOf keys state w).1.2 i = some a) :
    a = ExecState.start (contextOf i (keysOn R.param R.emuSeeds R.emuPairs i)) R.pub R.session := by
  by_cases hi : i ∈ R.D.1
  · simp [Run.startCutOf, hi] at h
  · simp only [Run.startCutOf, hi, ite_false] at h
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [agree i k hi hk]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- If no operator supplies a copy, every term contributes the default zero bit to the
reconstructed value. -/
theorem total_eq_zero (D : Coalition C) (st : C.Party → Option (ExecState C P))
    {f : ExecState C P → C.Term → Bit} (h : ∀ i a, st i = some a → ∀ T, f a T = 0) :
    total D st f = 0 := by
  rw [total_congr D st (f' := fun _ _ => 0) h]
  unfold total
  refine Finset.sum_eq_zero fun T _ => ?_
  cases (supplier D T).bind st <;> rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The start state has the schedule of the start. -/
theorem scheduled_start (R : Run C P) (ctx : Context C) :
    Scheduled Sym.start (R.label []) ctx (ExecState.start ctx R.pub R.session) := by
  simp [Scheduled, ExecState.start, Sym.start, Sym.tupleCounts, Sym.pendingWidth, Run.label,
    Program.labels, Program.sumFrom]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Two start states have the same copies of each term. -/
theorem sameAt_start (T : C.Term) (ctx ctx' : Context C) (pub : P) (session : ℕ) :
    SameAt T (ExecState.start ctx pub session) (ExecState.start ctx' pub session) := by
  simp [SameAt, ExecState.start]

/-- The start cuts of the real run and of the emulated run on keys that agree with the run are
related, when the same honest operators have keys. The two cuts have one state of the adversary
and two worlds with one cache of the hash oracles, the clear evaluation and new stream inputs. -/
theorem Run.rel_startCutOf_worlds (real : Hash C (OracleComp (unifSpec + hs))) (R : Run C P)
    {σ : Type} (keysL keysR : C.Party → Option (Tsig.Keys C))
    (agreeL : R.KeysAgree R.dealing.seed keysL) (agreeR : R.EmuKeysAgree keysR)
    (same : ∀ i, i ∉ R.D.1 → (keysL i).isSome = (keysR i).isSome)
    (state : σ) (wL wR : World hs C) (hw : wL.1 = wR.1) (full : ClearState P)
    (settledL : Settled wL (R.clear real R.program) full)
    (settledR : Settled wR (R.clear real R.program) full)
    (shifts : R.shifts = full.openings.map fun o => List.zipWith (· + ·) o.1 o.2)
    (freshL : FreshFrom R (R.session * labelSpace) wL)
    (freshR : FreshFrom R (R.session * labelSpace) wR) :
    R.Rel real σ [] (R.startCutOf keysL state wL) (R.startCutOf keysR state wR) := by
  have label : R.label ([] : Program P) = R.session * labelSpace := by
    simp [Run.label, Program.labels, Program.sumFrom]
  have zero : ∀ (keys : C.Party → Option (Tsig.Keys C)) (f : ExecState C P → C.Term → Bit),
      (∀ ctx T, f (ExecState.start ctx R.pub R.session) T = 0) →
      total R.D (R.startCutOf keys state wL).1.2 f = 0 := by
    intro keys f h
    refine total_eq_zero _ _ fun i a ha T => ?_
    by_cases hi : i ∈ R.D.1
    · simp [Run.startCutOf, hi] at ha
    · simp only [Run.startCutOf, hi, ite_false] at ha
      obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.1 ha
      exact h _ T
  have dev : ∀ (keys : C.Party → Option (Tsig.Keys C)) k g,
      deviation R.D (R.startCutOf keys state wL).1.2 k g = 0 := by
    intro keys k g
    unfold deviation
    rw [zero keys _ fun ctx T => by simp [ExecState.start],
      zero keys _ fun ctx T => by simp [ExecState.start],
      zero keys _ fun ctx T => by simp [ExecState.start]]
    simp
  have correct : ∀ (keys : C.Party → Option (Tsig.Keys C)),
      Correct R.D (R.startCutOf keys state wL).1.2 Sym.start [] [] := by
    intro keys _
    refine ⟨fun k v => ?_, fun h => by simp [Sym.start] at h, rfl,
      fun k T a hk => by simp [Sym.start] at hk⟩
    rw [zero keys _ fun ctx T => by simp [ExecState.start]]
    simp
  refine ⟨Sym.start, rfl, ?_⟩
  exact
    { adversary := rfl
      corrupt := fun i hi => ⟨by simp [Run.startCutOf, hi], by simp [Run.startCutOf, hi]⟩
      live := fun i => by
        by_cases hi : i ∈ R.D.1
        · simp [Run.startCutOf, hi]
        · simp [Run.startCutOf, hi, same i hi]
      scheduleL := fun i a h => by rw [Run.startCutOf_some agreeL h]; exact scheduled_start R _
      scheduleR := fun i a h => by rw [Run.emuStartCutOf_some agreeR h]; exact scheduled_start R _
      registers := fun i a b ha hb => by
        rw [Run.startCutOf_some agreeL ha, Run.emuStartCutOf_some agreeR hb]; rfl
      hash := hw
      freshL := by rw [label]; exact freshL
      freshR := by rw [label]; exact freshR
      clear := ⟨full, settledL, settledR, shifts⟩
      known := fun i a b ha hb T _ => by
        rw [Run.startCutOf_some agreeL ha, Run.emuStartCutOf_some agreeR hb]
        exact sameAt_start T _ _ _ _
      lackedL := fun i j a b ha hb T _ _ _ => by
        rw [Run.startCutOf_some agreeL ha, Run.startCutOf_some agreeL hb]
        exact sameAt_start T _ _ _ _
      lackedR := fun i j a b ha hb T _ _ _ => by
        rw [Run.emuStartCutOf_some agreeR ha, Run.emuStartCutOf_some agreeR hb]
        exact sameAt_start T _ _ _ _
      deviations := fun _ _ k g => (dev keysL k g).trans (dev keysR k g).symm
      correct := ⟨ClearState.start R.pub, by
          show Settled wL (R.clear real ([] : Program P)) (ClearState.start R.pub)
          simpa [Run.clear, Program.clearFrom] using Settled.of_pure wL (ClearState.start R.pub),
        fun _ => ⟨rfl, correct _, correct _⟩⟩
      rerandomized := fun h => by simp [Sym.start] at h
      checked := fun h => by simp [Sym.start] at h
      cleanChecked := fun h => by simp [Sym.start] at h
      views := views_empty _ (fun i a h => by rw [Run.startCutOf_some agreeL h]; rfl)
        (fun i a h => by rw [Run.emuStartCutOf_some agreeR h]; rfl)
      recordedL := fun _ _ _ _ ha hb T _ _ _ => by
        rw [Run.startCutOf_some agreeL ha, Run.startCutOf_some agreeL hb]
        exact sameAt_start T _ _ _ _
      recordedR := fun _ _ _ _ ha hb T _ _ _ => by
        rw [Run.emuStartCutOf_some agreeR ha, Run.emuStartCutOf_some agreeR hb]
        exact sameAt_start T _ _ _ _
      tailsR := TuplesTail.of_nil fun i a h => by rw [Run.emuStartCutOf_some agreeR h]; rfl }

/-- The start cuts of the real run and of the emulated run on keys that agree with the run are
related, when the same honest operators have keys. The two cuts have one state of the adversary
and one world. -/
theorem Run.rel_startCutOf (real : Hash C (OracleComp (unifSpec + hs))) (R : Run C P) {σ : Type}
    (keysL keysR : C.Party → Option (Tsig.Keys C)) (agreeL : R.KeysAgree R.dealing.seed keysL)
    (agreeR : R.EmuKeysAgree keysR) (same : ∀ i, i ∉ R.D.1 → (keysL i).isSome = (keysR i).isSome)
    (state : σ) (w : World hs C) (full : ClearState P)
    (settled : Settled w (R.clear real R.program) full)
    (shifts : R.shifts = full.openings.map fun o => List.zipWith (· + ·) o.1 o.2)
    (fresh : FreshFrom R (R.session * labelSpace) w) :
    R.Rel real σ [] (R.startCutOf keysL state w) (R.startCutOf keysR state w) :=
  R.rel_startCutOf_worlds real keysL keysR agreeL agreeR same state w w rfl full settled settled
    shifts fresh fresh

end ThresholdLeanXmss.Mpc
