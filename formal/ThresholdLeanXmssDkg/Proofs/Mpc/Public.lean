module

public import ThresholdLeanXmssDkg.Proofs.Mpc.AdversaryRound

/-!
# The contract of a public step

A public step is a local step with calls of `H`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open ThresholdLeanXmss.Mpc (Transports)
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {P ρ : Type}

/-! ## A phase with no round -/

/-- A local program computes the output from the local result without an exchange. -/
def zeroRound {α : Type} (l : OracleComp (unifSpec + hs) ρ) (g : ρ → Option α) :
    PartyM hs C E RealSpec α :=
  localStep l >>= fun r => OptionT.mk (pure (g r))

/-- The local steps of a program with no round, up to its end. -/
theorem advance_zeroRound {α : Type} (l : OracleComp (unifSpec + hs) ρ) (g : ρ → Option α) :
    advance (zeroRound (C := C) (E := E) l g).run = l >>= fun r => pure (Step.done (g r)) := by
  unfold zeroRound
  rw [advance_localStep_bind]
  rfl

section World

variable [indexDecEq : DecidableEq ι] [sampleRange : ∀ t, SampleableType (hs.Range t)]

/-- The result of operator `i` of a cut in a phase with no round. -/
def localResult (loc : ExecState C P → OracleComp (unifSpec + StreamWorld hs C) ρ)
    (g : ExecState C P → ρ → Option (ExecState C P)) (st : C.Party → Option (ExecState C P))
    (i : C.Party) : StateT (World hs C) ProbComp (Option (ExecState C P)) :=
  match st i with
  | some s => g s <$> simulateQ worldImpl (loc s)
  | none => pure none

/-- The first steps of programs that end after local steps with the results `Y`. -/
private theorem startSteps_ended {α : Type} (D : Coalition C)
    (program : C.Party → PartyM (StreamWorld hs C) C E RealSpec α)
    (Y : C.Party → StateT (World hs C) ProbComp (Option α))
    (h : ∀ i, i ∉ D.1 →
      worldRoles.honest (advance (program i).run) = Y i >>= fun o => pure (Step.done o)) :
    startSteps worldRoles D program =
      OverPermutation.sequenceFin (fun i => if i ∈ D.1 then pure none else Y i) >>= fun os =>
        pure fun i => Step.done (os i) := by
  unfold startSteps
  rw [← sequenceFin_bind_pure]
  congr 1
  funext i
  by_cases hi : i ∈ D.1
  · simp [hi]
  · simp only [hi, ite_false]
    exact h i hi

/-- A phase without an exchange runs the honest operators' local steps in sequence. -/
theorem phase_zeroRound (D : Coalition C) (net : NetAdversary (StreamWorld hs C) C E) (fuel : ℕ)
    (x : ExecM (StreamWorld hs C) C E P Unit)
    (loc : ExecState C P → OracleComp (unifSpec + StreamWorld hs C) ρ)
    (g : ExecState C P → ρ → Option (ExecState C P))
    (hx : ∀ s, x.runFrom s = zeroRound (loc s) (g s)) (c : Cut C P (World hs C) net.State) :
    phase worldRoles D net fuel x c =
      (OverPermutation.sequenceFin (fun i =>
        if i ∈ D.1 then pure none else localResult loc g c.1.2 i) >>= fun os =>
          pure (c.1.1, os)).run c.2 := by
  unfold phase executePhase
  rw [startSteps_ended D _ (localResult loc g c.1.2), bind_assoc]
  · congr 1
    refine bind_congr fun os => ?_
    rw [pure_bind, executeRounds_done]
    · rfl
    · intro i
      trivial
  · intro i _
    unfold localResult
    cases h : c.1.2 i with
    | none =>
      simp only [worldRoles]
      show simulateQ worldImpl (pure (Step.done none)) = _
      simp
    | some s =>
      simp only [hx, advance_zeroRound, worldRoles]
      simp [map_eq_bind_pure_comp]

/-- A public step with the hash calls of the world with the stream oracle makes no stream call. -/
theorem publicImpl_hiddenHash
    {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι]
    [∀ t, SampleableType (hs.Range t)] (real : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)
    {β : Type} (oa : OracleComp PublicSpec β) :
    simulateQ (publicImpl (hiddenHash real D).toHash) oa =
      Dkg.liftStreams (C := C) (simulateQ (publicImpl real.toHash) oa) := by
  induction oa using OracleComp.inductionOn with
  | pure b => simp [Dkg.liftStreams]
  | query_bind t k ih =>
    have head : simulateQ (publicImpl (hiddenHash real D).toHash) (liftM (OracleSpec.query t)) =
        Dkg.liftStreams (C := C)
          (simulateQ (publicImpl real.toHash) (liftM (OracleSpec.query t))) := by
      simp [publicImpl, hiddenHash]
    simp only [simulateQ_bind, ih, head, Dkg.liftStreams]

end World

/-! ## A public step -/

section Public

variable [Field E] [Algebra Bit E] (K : Constants C E)

/-- The registers `pub` in the state `a`. -/
def withPub (a : ExecState C P) (pub : P) : ExecState C P := { a with pub := pub }

/-- A public step at one operator is a program with no round. -/
theorem exec_public (hash : Hash C (OracleComp (unifSpec + hs))) (mode : ReshareMode)
    (em : Option (Emulation C)) (step : P → OracleComp PublicSpec (Option P))
    (s : ExecState C P) :
    (Program.exec hash K mode em ([.public step] : Program P)).runFrom s =
      zeroRound (simulateQ (publicImpl hash.toHash) (step s.pub)) (fun r => r.map (withPub s)) := by
  unfold zeroRound
  simp only [Program.exec, Instr.exec, ExecM.runFrom, party]
  simp
  refine bind_congr fun r => ?_
  cases r with
  | none => simp only [StateT.run_failure, OptionT.map_failure]; rfl
  | some pub => rfl

end Public

/-! ## The relation after a public step -/

section Relation

/-- A public step changes only the registers. -/
private theorem RecordedCopies.public {st os : C.Party → Option (ExecState C P)} (h : RecordedCopies st)
    (hos : ∀ i a', os i = some a' → ∃ a pub, st i = some a ∧ a' = withPub a pub) :
    RecordedCopies os := fun i j a' b' ha' hb' T hi hj hh => by
  obtain ⟨a, _, ha, rfl⟩ := hos i a' ha'
  obtain ⟨b, _, hb, rfl⟩ := hos j b' hb'
  exact h i j a b ha hb T hi hj hh

/-- The value of a sharing reads only the copies of the honest operators. -/
private theorem total_eq_of (D : Coalition C) (st st' : C.Party → Option (ExecState C P))
    {f f' : ExecState C P → C.Term → Bit}
    (h : ∀ i, i ∉ D.1 → ∀ T, (st i).map (f · T) = (st' i).map (f' · T)) :
    total D st f = total D st' f' := by
  unfold total
  refine Finset.sum_congr rfl fun T _ => ?_
  cases hs : supplier D T with
  | none => rfl
  | some i =>
    show ((st i).map (f · T)).getD 0 = ((st' i).map (f' · T)).getD 0
    rw [h i (supplier_honest hs) T]

/-- With all honest operators live, changing only the run state preserves any value independent
of that state. -/
theorem total_withRun (D : Coalition C) {st st₀ : C.Party → Option (ExecState C P)}
    (live : AllLive D st)
    (hz : ∀ i a, st i = some a → ∃ a₀ r, st₀ i = some a₀ ∧ a = { a₀ with run := r })
    (f : ExecState C P → C.Term → Bit) (hf : ∀ a₀ r, f { a₀ with run := r } = f a₀) :
    total D st f = total D st₀ f := by
  refine total_eq_of D st st₀ fun i hi T => ?_
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (live i hi)
  obtain ⟨a₀, r, ha₀, rfl⟩ := hz i _ ha
  rw [ha, ha₀, Option.map_some, Option.map_some, hf]

/-- Changing only the registers of surviving states preserves the contributions used to compute
sharing sums, clean cuts and splits under the liveness hypotheses. -/
theorem withPub_facts (D : Coalition C) (st os : C.Party → Option (ExecState C P))
    (h : ∀ i a', os i = some a' → ∃ a pub, st i = some a ∧ a' = withPub a pub)
    (corrupt : ∀ i ∈ D.1, st i = none) :
    (AllLive D os → ∀ f : ExecState C P → C.Term → Bit,
        (∀ a pub T, f (withPub a pub) T = f a T) → total D os f = total D st f) ∧
      (AllLive D os → NoSplit os → NoSplit st) ∧ (Clean D os → Clean D st) := by
  have live : AllLive D os → ∀ i a, st i = some a → ∃ pub, os i = some (withPub a pub) := by
    intro hl i a ha
    have hi : i ∉ D.1 := fun m => by simp [corrupt i m] at ha
    obtain ⟨a', h'⟩ := Option.isSome_iff_exists.1 (hl i hi)
    obtain ⟨a₀, pub, h0, rfl⟩ := h i a' h'
    obtain rfl : a₀ = a := Option.some.inj (h0.symm.trans ha)
    exact ⟨pub, h'⟩
  have tot : AllLive D os → ∀ f : ExecState C P → C.Term → Bit,
      (∀ a pub T, f (withPub a pub) T = f a T) → total D os f = total D st f := by
    intro hl f hf
    refine total_eq_of D _ _ fun i hi T => ?_
    obtain ⟨a', h'⟩ := Option.isSome_iff_exists.1 (hl i hi)
    obtain ⟨a, pub, ha, rfl⟩ := h i a' h'
    rw [h', ha]
    simp [hf]
  have split : AllLive D os → NoSplit os → NoSplit st := by
    intro hl hs i j a b ha hb T hi hj
    obtain ⟨pi, hi'⟩ := live hl i a ha
    obtain ⟨pj, hj'⟩ := live hl j b hb
    exact hs i j _ _ hi' hj' T hi hj
  refine ⟨tot, split, fun cl => ⟨?_, ?_, split cl.1 cl.2.2.1, fun k g => ?_⟩⟩
  · intro i hi
    obtain ⟨a', h'⟩ := Option.isSome_iff_exists.1 (cl.1 i hi)
    obtain ⟨a, pub, ha, rfl⟩ := h i a' h'
    simp [ha]
  · intro T
    have sup := cl.2.1 T
    cases hs : supplier D T with
    | none => simp [hs] at sup
    | some i =>
      obtain ⟨a', h'⟩ := Option.isSome_iff_exists.1 (cl.1 i (supplier_honest hs))
      obtain ⟨a, pub, ha, rfl⟩ := h i a' h'
      simp [ha]
  · have e : deviation D os k g = deviation D st k g := by
      unfold deviation
      congr 1
      · exact tot cl.1 _ fun _ _ _ => rfl
      · congr 1 <;> exact tot cl.1 _ fun _ _ _ => rfl
    rw [← e]
    exact cl.2.2.2 k g

variable [indexDecEq : DecidableEq ι] [sampleRange : ∀ t, SampleableType (hs.Range t)]

/-- A cached computation has one result. -/
theorem Settled.unique {α : Type} {w : World hs C}
    {x : OracleComp (unifSpec + StreamWorld hs C) α} {a b : α} (ha : Settled w x a)
    (hb : Settled w x b) : a = b := by
  unfold Settled at ha hb
  rw [ha] at hb
  exact congrArg Prod.fst ((pure_inj _ _).1 hb)

variable (real : Hash C (OracleComp (unifSpec + hs)))

/-- The clear evaluation of a public step from a state with no abort. A result with no abort has
the wires, the shadow wires and the circuits of the state before. -/
theorem clearStep_public {w : World hs C} {R : Run C P} {cs cs' : ClearState P}
    {step : P → OracleComp PublicSpec (Option P)}
    (h : Settled w (Instr.clearStep (hiddenHash real R.D).toHash R.dealing.seed (some R.emuSeeds) cs
      (.public step)) cs') (ok : cs'.failed = false) :
    cs.failed = false ∧ cs'.circuits = cs.circuits ∧ cs'.wires = cs.wires ∧
      cs'.shadow = cs.shadow := by
  unfold Instr.clearStep at h
  by_cases hf : cs.failed = true
  · rw [ite_eq_left hf] at h
    obtain rfl := Settled.unique h (Settled.of_pure _ cs)
    rw [hf] at ok
    cases ok
  · rw [ite_eq_right hf] at h
    obtain ⟨o, ho, h2⟩ := h.bind_inv
    cases o with
    | none =>
      obtain rfl := Settled.unique h2 (Settled.of_pure _ _)
      cases ok
    | some s₁ =>
      obtain rfl := Settled.unique h2 (Settled.of_pure _ _)
      unfold Instr.clear at ho
      obtain ⟨r, _, hr⟩ := ho.bind_inv
      have e := Settled.unique hr (Settled.of_pure _ _)
      cases r with
      | none => cases e
      | some pub =>
        obtain rfl : cs' = { cs with pub := pub } := Option.some.inj e
        exact ⟨by simpa using hf, rfl, rfl, rfl⟩

/-- The relation after a public step. Each operator has its state before with new registers, or
it aborted. The registers and the aborts are the same in the two runs, the caches of the hash
oracles are equal and not smaller, and the caches of the streams are the caches before. -/
private theorem Related.public (R : Run C P) {σ : Type} {pre : Program P} {s : Sym}
    (step : P → OracleComp PublicSpec (Option P)) {cL cR : Cut C P (World hs C) σ}
    (hsym : pre.symFrom Sym.start = some s) (idle : s.stage = .idle)
    (path : pre ++ [.public step] <+: R.program) (rel : Related real R pre s cL cR)
    (osL osR : C.Party → Option (ExecState C P))
    (hos : ∀ i, ∃ r : Option P, osL i = (cL.1.2 i).bind (fun a => r.map (withPub a)) ∧
      osR i = (cR.1.2 i).bind (fun a => r.map (withPub a)))
    (wL wR : World hs C) (hh : wL.1 = wR.1) (hsL : wL.2 = cL.2.2) (hsR : wR.2 = cR.2.2)
    (hle : cL.2.1 ≤ wL.1) :
    Related real R (pre ++ [.public step]) s ((cL.1.1, osL), wL) ((cR.1.1, osR), wR) := by
  have label : R.label (pre ++ [Instr.public step]) = R.label pre := by
    simp [Run.label, Program.labels, sumFrom_append_single _ hsym, Instr.labels]
  have leL : cL.2 ≤ wL := ⟨hle, le_of_eq hsL.symm⟩
  have leR : cR.2 ≤ wR := ⟨by rw [← hh, ← rel.hash]; exact hle, le_of_eq hsR.symm⟩
  have both : ∀ i a' b', osL i = some a' → osR i = some b' →
      ∃ a b pub, cL.1.2 i = some a ∧ cR.1.2 i = some b ∧ a' = withPub a pub ∧
        b' = withPub b pub := by
    intro i a' b' hl hr
    obtain ⟨r, hL, hR⟩ := hos i
    rw [hL] at hl
    rw [hR] at hr
    cases ha : cL.1.2 i with
    | none => simp [ha] at hl
    | some a =>
      cases hb : cR.1.2 i with
      | none => simp [hb] at hr
      | some b =>
        cases r with
        | none => simp [ha] at hl
        | some pub =>
          refine ⟨a, b, pub, rfl, rfl, ?_, ?_⟩
          · simpa [ha] using hl.symm
          · simpa [hb] using hr.symm
  have inL : ∀ i a', osL i = some a' → ∃ a pub, cL.1.2 i = some a ∧ a' = withPub a pub := by
    intro i a' hl
    obtain ⟨r, hL, _⟩ := hos i
    rw [hL] at hl
    cases ha : cL.1.2 i with
    | none => simp [ha] at hl
    | some a =>
      cases r with
      | none => simp [ha] at hl
      | some pub => exact ⟨a, pub, rfl, by simpa [ha] using hl.symm⟩
  have inR : ∀ i b', osR i = some b' → ∃ b pub, cR.1.2 i = some b ∧ b' = withPub b pub := by
    intro i b' hr
    obtain ⟨r, _, hR⟩ := hos i
    rw [hR] at hr
    cases hb : cR.1.2 i with
    | none => simp [hb] at hr
    | some b =>
      cases r with
      | none => simp [hb] at hr
      | some pub => exact ⟨b, pub, rfl, by simpa [hb] using hr.symm⟩
  have liveR : AllLive R.D osL → AllLive R.D osR := by
    intro hl i hi
    obtain ⟨a', h'⟩ := Option.isSome_iff_exists.1 (hl i hi)
    obtain ⟨r, hL, hR⟩ := hos i
    rw [hL] at h'
    cases ha : cL.1.2 i with
    | none => simp [ha] at h'
    | some a =>
      have hb : (cR.1.2 i).isSome := by rw [← rel.live i, ha]; rfl
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hb
      cases r with
      | none => simp [ha] at h'
      | some pub => rw [hR, hb]; rfl
  obtain ⟨totL, splitL, cleanL⟩ := withPub_facts R.D cL.1.2 osL inL fun i hi => (rel.corrupt i hi).1
  obtain ⟨totR, splitR, cleanR⟩ := withPub_facts R.D cR.1.2 osR inR fun i hi => (rel.corrupt i hi).2
  have liveBefore : AllLive R.D osL → AllLive R.D cL.1.2 := by
    intro hl i hi
    obtain ⟨a', h'⟩ := Option.isSome_iff_exists.1 (hl i hi)
    obtain ⟨a, pub, ha, _⟩ := inL i a' h'
    simp [ha]
  have dev : ∀ (st os : C.Party → Option (ExecState C P)),
      (∀ f : ExecState C P → C.Term → Bit,
        (∀ a pub T, f (withPub a pub) T = f a T) → total R.D os f = total R.D st f) →
      ∀ k g, deviation R.D os k g = deviation R.D st k g := by
    intro st os tot k g
    unfold deviation
    congr 1
    · exact tot _ fun _ _ _ => rfl
    · congr 1 <;> exact tot _ fun _ _ _ => rfl
  obtain ⟨full, hfL, hfR, hshift⟩ := rel.clear
  obtain ⟨rest, hrest⟩ := path
  have settled : ∃ cs', Settled cL.2 (R.clear real (pre ++ [Instr.public step])) cs' := by
    have e : R.clear real R.program = R.clear real (pre ++ [Instr.public step]) >>= fun cs =>
        Program.clearFrom (hiddenHash real R.D).toHash R.dealing.seed (some R.emuSeeds) rest
          cs := by
      rw [← hrest]
      simp [Run.clear, Program.clearFrom, List.foldlM_append]
    rw [e] at hfL
    obtain ⟨cs', h1, _⟩ := hfL.bind_inv
    exact ⟨cs', h1⟩
  obtain ⟨cs', hcs'⟩ := settled
  obtain ⟨cs, hcs, hcorr⟩ := rel.correct
  have hstep : Settled cL.2 (Instr.clearStep (hiddenHash real R.D).toHash R.dealing.seed
      (some R.emuSeeds) cs (.public step)) cs' := by
    have h := hcs'
    rw [Run.clear_append] at h
    obtain ⟨cs₀, h0, h1⟩ := h.bind_inv
    obtain rfl : cs₀ = cs := Settled.unique h0 hcs
    exact h1
  exact
    { adversary := rel.adversary
      corrupt := fun i hi => by
        obtain ⟨r, hL, hR⟩ := hos i
        refine ⟨?_, ?_⟩
        · show osL i = none
          rw [hL, (rel.corrupt i hi).1]
          rfl
        · show osR i = none
          rw [hR, (rel.corrupt i hi).2]
          rfl
      live := fun i => by
        obtain ⟨r, hL, hR⟩ := hos i
        have hlive := rel.live i
        show (osL i).isSome = (osR i).isSome
        rw [hL, hR]
        cases ha : cL.1.2 i with
        | none =>
          rw [ha] at hlive
          cases hb : cR.1.2 i with
          | none => rfl
          | some b => rw [hb] at hlive; cases hlive
        | some a =>
          rw [ha] at hlive
          cases hb : cR.1.2 i with
          | none => rw [hb] at hlive; cases hlive
          | some b => cases r <;> rfl
      scheduleL := fun i a' h => by
        obtain ⟨a, pub, ha, rfl⟩ := inL i a' h
        rw [label]
        exact rel.scheduleL i a ha
      scheduleR := fun i b' h => by
        obtain ⟨b, pub, hb, rfl⟩ := inR i b' h
        rw [label]
        exact rel.scheduleR i b hb
      registers := fun i a' b' hl hr => by
        obtain ⟨a, b, pub, _, _, rfl, rfl⟩ := both i a' b' hl hr
        rfl
      hash := hh
      freshL := by
        rw [label]
        intro x hx
        exact rel.freshL x (by rw [← hsL]; exact hx)
      freshR := by
        rw [label]
        intro x hx
        exact rel.freshR x (by rw [← hsR]; exact hx)
      clear := ⟨full, hfL.mono leL, hfR.mono leR, hshift⟩
      known := fun i a' b' hl hr T hT => by
        obtain ⟨a, b, pub, ha, hb, rfl, rfl⟩ := both i a' b' hl hr
        exact rel.known i a b ha hb T hT
      lackedL := fun i j a' b' hi hj T hT hiT hjT => by
        obtain ⟨a, pa, ha, rfl⟩ := inL i a' hi
        obtain ⟨b, pb, hb, rfl⟩ := inL j b' hj
        exact rel.lackedL i j a b ha hb T hT hiT hjT
      lackedR := fun i j a' b' hi hj T hT hiT hjT => by
        obtain ⟨a, pa, ha, rfl⟩ := inR i a' hi
        obtain ⟨b, pb, hb, rfl⟩ := inR j b' hj
        exact rel.lackedR i j a b ha hb T hT hiT hjT
      deviations := fun hl hs k g => by
        show deviation R.D osL k g = deviation R.D osR k g
        rw [dev cL.1.2 osL (totL hl), dev cR.1.2 osR (totR (liveR hl))]
        exact rel.deviations (liveBefore hl) (splitL hl hs) k g
      correct := ⟨cs', hcs'.mono leL, fun ok => by
        obtain ⟨okBefore, hc, hw, hsw⟩ := clearStep_public real hstep ok
        obtain ⟨hcirc, hL, hR⟩ := hcorr okBefore
        refine ⟨hc.trans hcirc, fun cl => ⟨fun k v => ?_, fun h => by simp [idle] at h,
            by rw [hw]; exact (hL (cleanL cl)).2.2.1, fun k T a hk ha => ?_⟩,
          fun cl => ⟨fun k v => ?_, fun h => by simp [idle] at h,
            by rw [hsw]; exact (hR (cleanR cl)).2.2.1, fun k T a hk ha => ?_⟩⟩
        · show total R.D osL _ = _
          rw [totL cl.1 _ fun _ _ _ => rfl, hw]
          exact (hL (cleanL cl)).1 k v
        · cases hi : supplier R.D T with
          | none => simp [hi] at ha
          | some i =>
            simp only [hi, Option.bind_some] at ha
            obtain ⟨a₀, pa, ha₀, rfl⟩ := inL i a ha
            rw [hw]
            exact (hL (cleanL cl)).2.2.2 k T a₀ hk (by simp only [hi, Option.bind_some]; exact ha₀)
        · show total R.D osR _ = _
          rw [totR cl.1 _ fun _ _ _ => rfl, hsw]
          exact (hR (cleanR cl)).1 k v
        · cases hi : supplier R.D T with
          | none => simp [hi] at ha
          | some i =>
            simp only [hi, Option.bind_some] at ha
            obtain ⟨a₀, pa, ha₀, rfl⟩ := inR i a ha
            rw [hsw]
            exact (hR (cleanR cl)).2.2.2 k T a₀ hk (by simp only [hi, Option.bind_some]; exact ha₀)⟩
      rerandomized := fun h => by simp [idle] at h
      checked := fun h => by simp [idle] at h
      cleanChecked := fun h => by simp [idle] at h
      views := Views.step (fun _ => 0) rel.views (fun _ n hn => by simpa using hn)
        (fun i a' h => by obtain ⟨a, pub, ha, rfl⟩ := inL i a' h; exact ⟨a, ha, fun T _ => rfl⟩)
        (fun i a' h => by obtain ⟨a, pub, ha, rfl⟩ := inR i a' h; exact ⟨a, ha, fun T _ => rfl⟩)
      recordedL := rel.recordedL.public inL
      recordedR := rel.recordedR.public inR
      tailsR := rel.tailsR.of_tuples fun i a' h => by
        obtain ⟨a, pub, ha, rfl⟩ := inR i a' h; exact ⟨a, ha, rfl⟩ }

end Relation

/-! ## The contract of a public step -/

section Contract

variable [indexDecEq : DecidableEq ι] [sampleRange : ∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E]
  (real : Hash C (OracleComp (unifSpec + hs))) (K : Constants C E)

/-- A public step produces equal registers or a common abort. The runs extend equal hash caches
and preserve their stream caches. -/
private theorem publicStep_transports (R : Run C P) {σ : Type} {pre : Program P} {s : Sym}
    (step : P → OracleComp PublicSpec (Option P)) {cL cR : Cut C P (World hs C) σ}
    (rel : Related real R pre s cL cR) (i : C.Party) (wL wR : World hs C)
    (hJ : wL.1 = wR.1 ∧ wL.2 = cL.2.2 ∧ wR.2 = cR.2.2 ∧ cL.2.1 ≤ wL.1) :
    Transports 0
      (fun a b : Option (ExecState C P) × World hs C =>
        (∃ r : Option P, a.1 = (cL.1.2 i).bind (fun x => r.map (withPub x)) ∧
          b.1 = (cR.1.2 i).bind (fun x => r.map (withPub x))) ∧
        a.2.1 = b.2.1 ∧ a.2.2 = cL.2.2 ∧ b.2.2 = cR.2.2 ∧ cL.2.1 ≤ a.2.1)
      ((if i ∈ R.D.1 then pure none else
        localResult (fun x => simulateQ (publicImpl (hiddenHash real R.D).toHash) (step x.pub))
          (fun x r => r.map (withPub x)) cL.1.2 i).run wL)
      ((if i ∈ R.D.1 then pure none else
        localResult (fun x => simulateQ (publicImpl (hiddenHash real R.D).toHash) (step x.pub))
          (fun x r => r.map (withPub x)) cR.1.2 i).run wR) := by
  obtain ⟨h1, h2, h3, h4⟩ := hJ
  by_cases hi : i ∈ R.D.1
  · simp only [hi, ite_true, StateT.run_pure]
    refine transports_pure _ _ _ ⟨⟨none, ?_, ?_⟩, h1, h2, h3, h4⟩
    · rw [(rel.corrupt i hi).1]; rfl
    · rw [(rel.corrupt i hi).2]; rfl
  · simp only [hi, ite_false]
    unfold localResult
    have hlive := rel.live i
    cases ha : cL.1.2 i with
    | none =>
      rw [ha] at hlive
      cases hb : cR.1.2 i with
      | none =>
        simp only [StateT.run_pure]
        exact transports_pure _ _ _ ⟨⟨none, rfl, rfl⟩, h1, h2, h3, h4⟩
      | some b => rw [hb] at hlive; cases hlive
    | some a =>
      rw [ha] at hlive
      cases hb : cR.1.2 i with
      | none => rw [hb] at hlive; cases hlive
      | some b =>
        have pub : a.pub = b.pub := rel.registers i a b ha hb
        simp only [publicImpl_hiddenHash, StateT.run_map, pub]
        refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_
          (transports_map_map (transports_liftStreams
            (simulateQ (publicImpl real.toHash) (step b.pub)) wL wR h1) _ _)
        rintro x y ⟨x₀, y₀, ⟨e1, e2, e3, e4, e5⟩, rfl, rfl⟩
        refine ⟨⟨x₀.1, rfl, ?_⟩, e2, e3.trans h2, e4.trans h3, h4.trans e5⟩
        simp [e1]

/-- The contract of a public step, in each reshare mode. -/
theorem publicContract [Fintype E] (mode : ReshareMode) : PublicContract real K mode P := by
  intro step R _ s s' pre next path hsym net admits
  obtain ⟨net₀, rfl⟩ := admits
  intro (cL : Cut C P (World hs C) net₀.State) (cR : Cut C P (World hs C) net₀.State) h fuel _
  obtain ⟨s₀, hs₀, rel⟩ := h
  obtain rfl : s₀ = s := Option.some.inj (hs₀.symm.trans hsym)
  have hn : s₀.stage = .idle ∧ s₀ = s' := by simpa [Instr.next] using next
  obtain ⟨idle, rfl⟩ := hn
  show Transports 0 (R.Rel real net₀.State (pre ++ [.public step]))
    (phase worldRoles R.D (liftNet net₀) fuel
      (Program.exec (hiddenHash real R.D) K mode none [.public step]) cL)
    (phase worldRoles R.D (liftNet net₀) fuel
      (Program.exec (hiddenHash real R.D) K mode (some ⟨R.D, R.shifts⟩) [.public step]) cR)
  rw [phase_zeroRound R.D (liftNet net₀) fuel _ _ _
      (exec_public K (hiddenHash real R.D) mode none step) cL,
    phase_zeroRound R.D (liftNet net₀) fuel _ _ _
      (exec_public K (hiddenHash real R.D) mode (some ⟨R.D, R.shifts⟩) step) cR]
  have seq := transports_sequenceFin
    (fun wL wR : World hs C => wL.1 = wR.1 ∧ wL.2 = cL.2.2 ∧ wR.2 = cR.2.2 ∧ cL.2.1 ≤ wL.1)
    (fun i => if i ∈ R.D.1 then pure none else
      localResult (fun x => simulateQ (publicImpl (hiddenHash real R.D).toHash) (step x.pub))
        (fun x r => r.map (withPub x)) cL.1.2 i)
    (fun i => if i ∈ R.D.1 then pure none else
      localResult (fun x => simulateQ (publicImpl (hiddenHash real R.D).toHash) (step x.pub))
        (fun x r => r.map (withPub x)) cR.1.2 i)
    (fun i a b => ∃ r : Option P, a = (cL.1.2 i).bind (fun x => r.map (withPub x)) ∧
      b = (cR.1.2 i).bind (fun x => r.map (withPub x)))
    (fun i wL wR hJ => publicStep_transports real R step rel i wL wR hJ)
    cL.2 cR.2 ⟨rel.hash, rfl, rfl, le_rfl⟩
  have fin := transports_bind_run (ε' := 0)
    (S := fun (a b : (net₀.State × (C.Party → Option (ExecState C P))) × World hs C) =>
      R.Rel real net₀.State (pre ++ [.public step]) a b)
    (f := fun os => pure (cL.1.1, os)) (g := fun os => pure (cR.1.1, os)) seq
    fun a b hab => by
      simp only [StateT.run_pure]
      exact transports_pure _ _ _ ⟨s₀, symFrom_append_single hs₀ next,
        rel.public real R step hs₀ idle path a.1 b.1 hab.1 a.2 b.2 hab.2.1 hab.2.2.1
          hab.2.2.2.1 hab.2.2.2.2⟩
  rw [zero_add] at fin
  exact fin

end Contract

end ThresholdLeanXmss.Mpc
