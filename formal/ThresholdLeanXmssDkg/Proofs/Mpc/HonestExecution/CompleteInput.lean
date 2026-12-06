module

public import ThresholdLeanXmssDkg.Proofs.Mpc.HonestExecution.Complete

/-!
# The completeness step of `input`

In an honest run each operator reads the PRF values of its terms.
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

/-! ## Computations with a cached result that keep the streams -/

/-- **Cached run**. Each execution preserves the stream cache and leaves the computation settled
at its result. -/
def CachedRun {α : Type} (X : OracleComp (unifSpec + StreamWorld hs C) α) : Prop :=
  ∀ w z, z ∈ support ((simulateQ worldImpl X).run w) → z.2.2 = w.2 ∧ Settled z.2 X z.1

/-- Returning a fixed value leaves the oracle caches unchanged and repeats the same result. -/
theorem cachedRun_pure {α : Type} (a : α) : CachedRun (hs := hs) (C := C) (pure a) := by
  intro w z h
  rw [simulateQ_pure, StateT.run_pure] at h
  simp only [support_pure, Set.mem_singleton_iff] at h
  subst h
  exact ⟨rfl, Settled.of_pure _ _⟩

/-- Sequencing computations with cached replay preserves cached replay. -/
theorem CachedRun.bind {α β : Type} {X : OracleComp (unifSpec + StreamWorld hs C) α}
    {f : α → OracleComp (unifSpec + StreamWorld hs C) β} (hX : CachedRun X)
    (hf : ∀ a, CachedRun (f a)) : CachedRun (X >>= f) := by
  intro w z h
  rw [simulateQ_bind, StateT.run_bind] at h
  simp only [support_bind, Set.mem_iUnion] at h
  obtain ⟨p, hp, hz⟩ := h
  obtain ⟨s1, h1⟩ := hX w p hp
  obtain ⟨s2, h2⟩ := hf p.1 p.2 z hz
  exact ⟨s2.trans s1, Settled.bind (h1.mono (run_support_le _ p.2 z hz)) h2⟩

private theorem CachedRun.map {α β : Type} {X : OracleComp (unifSpec + StreamWorld hs C) α} (f : α → β)
    (hX : CachedRun X) : CachedRun (f <$> X) := by
  rw [map_eq_bind_pure_comp]
  exact hX.bind fun _ => cachedRun_pure _

/-- A list traversal has cached replay if each element computation does. -/
theorem CachedRun.mapM {α β : Type} {f : α → OracleComp (unifSpec + StreamWorld hs C) β} :
    ∀ (l : List α), (∀ x ∈ l, CachedRun (f x)) → CachedRun (l.mapM f)
  | [], _ => by simpa using cachedRun_pure ([] : List β)
  | x :: l, h => by
    rw [List.mapM_cons]
    exact (h x (by simp)).bind fun _ =>
      (CachedRun.mapM l fun y hy => h y (by simp [hy])).bind fun _ => cachedRun_pure _

private theorem CachedRun.flatMapM {α β : Type} {f : α → OracleComp (unifSpec + StreamWorld hs C) (List β)} :
    ∀ (l : List α), (∀ x ∈ l, CachedRun (f x)) → CachedRun (l.flatMapM f)
  | [], _ => by simpa using cachedRun_pure ([] : List β)
  | x :: l, h => by
    rw [List.flatMapM_cons]
    exact (h x (by simp)).bind fun _ =>
      (CachedRun.flatMapM l fun y hy => h y (by simp [hy])).bind fun _ => cachedRun_pure _

/-- A computation with no stream call and a cached result. -/
theorem cachedRun_liftStreams {β : Type} {oa : OracleComp (unifSpec + hs) β}
    (h : Settles (Dkg.liftStreams (C := C) oa)) : CachedRun (Dkg.liftStreams (C := C) oa) :=
  fun w z hz => ⟨liftStreams_support_snd oa w z hz, h w z hz⟩

/-! ## Inversions of cached lists -/

private theorem Settled.map_inv {α β : Type} {w : World hs C}
    {X : OracleComp (unifSpec + StreamWorld hs C) α} {f : α → β} {b : β}
    (h : Settled w (f <$> X) b) : ∃ a, Settled w X a := by
  rw [map_eq_bind_pure_comp] at h
  obtain ⟨a, ha, _⟩ := h.bind_inv
  exact ⟨a, ha⟩

private theorem Settled.flatMapM_inv {α β : Type} {w : World hs C}
    {f : α → OracleComp (unifSpec + StreamWorld hs C) (List β)} :
    ∀ (l : List α) {r : List β}, Settled w (l.flatMapM f) r → ∀ x ∈ l, ∃ v, Settled w (f x) v
  | [], _, _ => by simp
  | x :: l, r, h => by
    rw [List.flatMapM_cons] at h
    obtain ⟨b, hb, h1⟩ := h.bind_inv
    obtain ⟨bs, hbs, _⟩ := h1.bind_inv
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨b, hb⟩
    · exact Settled.flatMapM_inv l hbs y hy

/-! ## The phase of `input` in an honest run -/

section Step

variable (real : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E]
  (K : Constants C E) (mode : ReshareMode)

omit [Field E] [Algebra Bit E] in
/-- The hash calls of `input` at one operator have a cached result and keep the streams. -/
private theorem cachedRun_inputLocal (prfs : ∀ seed x, Settles (Dkg.liftStreams (C := C) (real.prf seed x)))
    (D : Coalition C) (block : Block) (a : ExecState C P) :
    CachedRun (inputLocal (hiddenHash real D) block a) := by
  refine CachedRun.mapM _ fun T _ => ?_
  split
  · exact CachedRun.flatMapM _ fun x _ =>
      (cachedRun_liftStreams (prfs (a.ctx.keys.seed T) x)).map _
  · exact cachedRun_pure _

omit [Field E] [Algebra Bit E] in
/-- A cached result of the hash calls of `input` has each PRF value of a held term cached. -/
private theorem Settled.inputLocal_cells (D : Coalition C) (block : Block) (a : ExecState C P)
    {w : World hs C} {r : List (List Bit)} (h : Settled w (inputLocal (hiddenHash real D) block a) r) :
    ∀ T, a.ctx.self ∈ C.holders T → ∀ x ∈ block.points,
      Settled w ((hiddenHash real D).toHash.prf (a.ctx.keys.seed T) x)
        (cachedPrf real D w (a.ctx.keys.seed T) x) := by
  intro T hT x hx
  obtain ⟨h1, -⟩ := Settled.mapM_inv ([] : List Bit) C.terms h
  have hc := h1 T (Finset.mem_toList.2 (Finset.mem_univ T))
  simp only [hT, ↓reduceIte] at hc
  obtain ⟨v, hv⟩ := Settled.flatMapM_inv _ hc x hx
  obtain ⟨u, hu⟩ := Settled.map_inv hv
  unfold cachedPrf
  rw [settledValue_eq _ hu]
  exact hu

/-- In an honest input phase, each surviving operator computes its input state from cached PRF
values and the stream cache stays fixed. -/
private theorem phase_input_support (prfs : ∀ seed x, Settles (Dkg.liftStreams (C := C) (real.prf seed x)))
    (D : Coalition C) (net : NetAdversary (StreamWorld hs C) C E) (fuel : ℕ) (block : Block)
    (select : P → ℕ) (c : Cut C P (World hs C) net.State)
    (corrupt : ∀ i ∈ D.1, c.1.2 i = none) (z : Cut C P (World hs C) net.State)
    (hz : z ∈ support (phase worldRoles D net fuel
      (Program.exec (hiddenHash real D) K mode none [.input block select]) c)) :
    z.1 = (mapCut D (inputState (cachedPrf real D z.2) block select) c).1 ∧ c.2 ≤ z.2 ∧
      z.2.2 = c.2.2 ∧
      ∀ i a, c.1.2 i = some a → ∀ T, a.ctx.self ∈ C.holders T → ∀ x ∈ block.points,
        Settled z.2 ((hiddenHash real D).toHash.prf (a.ctx.keys.seed T) x)
          (cachedPrf real D z.2 (a.ctx.keys.seed T) x) := by
  rw [phase_zeroRound D net fuel _ _ _ (exec_input K (hiddenHash real D) mode none block select) c,
    StateT.run_bind] at hz
  simp only [support_bind, Set.mem_iUnion, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  have facts := support_sequenceFin (fun w w' : World hs C => w ≤ w' ∧ w'.2 = w.2)
    (fun w => ⟨le_rfl, rfl⟩) (fun a b c h1 h2 => ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩)
    (fun (i : C.Party) (o : Option (ExecState C P)) (w : World hs C) =>
      (c.1.2 i = none → o = none) ∧ ∀ a, c.1.2 i = some a → ∃ r,
        o = some (inputSet block select a r) ∧ Settled w (inputLocal (hiddenHash real D) block a) r)
    (fun i o w w' h hle => ⟨h.1, fun a ha => (h.2 a ha).imp fun r hr => ⟨hr.1, hr.2.mono hle.1⟩⟩)
    _ (fun i w z hz => ?_) c.2 y hy
  rotate_left
  · by_cases hi : i ∈ D.1
    · simp only [hi, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨⟨le_rfl, rfl⟩, fun _ => rfl, fun a ha => by simp [corrupt i hi] at ha⟩
    · simp only [hi, ↓reduceIte] at hz
      unfold localResult at hz
      cases ha : c.1.2 i with
      | none =>
        rw [ha, StateT.run_pure] at hz
        simp only [support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact ⟨⟨le_rfl, rfl⟩, fun _ => rfl, fun a h => by simp at h⟩
      | some a =>
        rw [ha, StateT.run_map, support_map] at hz
        obtain ⟨p, hp, rfl⟩ := hz
        obtain ⟨snd, set⟩ := cachedRun_inputLocal real prfs D block a w p hp
        exact ⟨⟨run_support_le _ w p hp, snd⟩, fun h => by simp at h, fun a' ha' => by
          obtain rfl : a = a' := Option.some.inj ha'
          exact ⟨p.1, rfl, set⟩⟩
  obtain ⟨⟨le, snd⟩, hyi⟩ := facts
  have cells : ∀ i a, c.1.2 i = some a → ∀ T, a.ctx.self ∈ C.holders T → ∀ x ∈ block.points,
      Settled y.2 ((hiddenHash real D).toHash.prf (a.ctx.keys.seed T) x)
        (cachedPrf real D y.2 (a.ctx.keys.seed T) x) := by
    intro i a ha
    obtain ⟨r, -, hr⟩ := (hyi i).2 a ha
    exact hr.inputLocal_cells real D block a
  refine ⟨?_, le, snd, cells⟩
  show (c.1.1, y.1) = (c.1.1, fun i => if i ∈ D.1 then none else (c.1.2 i).map _)
  congr 1
  funext i
  by_cases hi : i ∈ D.1
  · simp only [hi, ↓reduceIte]
    exact (hyi i).1 (corrupt i hi)
  · simp only [hi, ↓reduceIte]
    cases ha : c.1.2 i with
    | none => exact (hyi i).1 ha
    | some a =>
      obtain ⟨r, hr, hset⟩ := (hyi i).2 a ha
      have e := Settled.unique hset (inputLocal_settled (hiddenHash real D) block y.2
        (cachedPrf real D y.2) a (cells i a ha))
      rw [hr, e, inputSet_map]
      rfl

/-- The lemma of `input` for completeness, with no error, when each PRF value has a cached
result. -/
theorem completeStep_input (prfs : ∀ seed x, Settles (Dkg.liftStreams (C := C) (real.prf seed x)))
    (block : Block) (select : P → ℕ) :
    CompleteStep real K mode (P := P) (.input block select) fun _ => 0 := by
  intro R proper empty s s' pre next path hsym net _ (c : Cut C P (World hs C) net.State)
    ⟨corrupt, s₀, hs₀, sched, fresh, cs, hcs, good⟩ fuel _
  obtain rfl : s₀ = s := Option.some.inj (hs₀.symm.trans hsym)
  have next' := next
  simp only [Instr.next] at next'
  split_ifs at next' with hcond
  cases next'
  have hst := hcond.1
  show Pr{let c' ← (phase worldRoles R.D net fuel
      (Program.exec (hiddenHash real R.D) K mode none [.input block select]) c)}[
        ¬ R.CompleteInv real net.State (pre ++ [.input block select]) c'] ≤ 0
  refine le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => not_not.2 ?_)
  obtain ⟨hz1, le, snd, cells⟩ := phase_input_support real K mode prfs R.D net fuel block select c
    corrupt z hz
  set pv := cachedPrf real R.D z.2
  set c' := mapCut R.D (inputState pv block select) c
  have st : z.1.2 = c'.1.2 := congrArg Prod.snd hz1
  have label : R.label (pre ++ [Instr.input block select]) = R.label pre := by
    simp [Run.label, Program.labels, sumFrom_append_single _ hs₀, Instr.labels]
  have hl0 : s₀.layers = 0 := layers_of_symFrom pre Sym.start s₀ hs₀ (fun _ => rfl) hst
  have hc : ∀ k, block.circuit k = block.circuit 0 :=
    circuit_of_static (static_of_mem (select := select) proper.1 (path.subset (by simp)))
  have ctx : ∀ i a, c.1.2 i = some a →
      a.ctx = contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i) := fun i a ha =>
    (sched i a ha).1
  have len : ∀ i a, c.1.2 i = some a → a.blocks.length = s₀.blocks.length := fun i a ha =>
    (sched i a ha).2.2.1
  have keyOf : ∀ {i : C.Party} {a : ExecState C P} {T : C.Term}, c.1.2 i = some a →
      i ∈ C.holders T → a.ctx.keys.seed T = R.dealing.seed T := by
    intro i a T ha hT
    rw [ctx i a ha]
    simp [contextOf, keysOn, hT]
  have selfOf : ∀ {i : C.Party} {a : ExecState C P}, c.1.2 i = some a → a.ctx.self = i := by
    intro i a ha
    rw [ctx i a ha]
    rfl
  refine ⟨fun i hi => by rw [st]; simp [c', mapCut, hi], _, symFrom_append_single hs₀ next,
    fun j a' h => ?_, ?_, ?_⟩
  · rw [st] at h
    obtain ⟨_, a, ha, rfl⟩ := mapCut_some h
    rw [label]
    exact (sched j a ha).input pv block select hst hl0 (hc _)
  · rw [label]
    intro x hx
    exact fresh x (by rw [← snd]; exact hx)
  have settledPre : Settled z.2 (R.clearReal real pre) cs := hcs.mono le
  by_cases hfail : cs.failed = false
  · obtain ⟨clean, hcirc, hcorr, hpub⟩ := good hfail
    have corr := hcorr clean
    have lw : cs.wires.length = s₀.blocks.length := corr.2.2.1
    have prf : ∀ T, ∀ x ∈ block.points,
        Settled z.2 ((hiddenHash real R.D).toHash.prf (R.dealing.seed T) x)
          (pv (R.dealing.seed T) x) := by
      intro T x hx
      obtain ⟨i, hi⟩ := supplier_some R.D T
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (clean.1 i (supplier_honest hi))
      have h := cells i a ha T (by rw [selfOf ha]; exact supplier_holds hi) x hx
      rwa [keyOf ha (supplier_holds hi)] at h
    have values : Settled z.2 (block.points.mapM (Tsig.F (hiddenHash real R.D).toHash R.dealing.seed))
        (block.points.map fun x =>
          (C.terms.map fun T => pv (R.dealing.seed T) x).foldl Tsig.xor ⟨0, 0⟩) := by
      refine Settled.mapM' _ fun x hx => ?_
      unfold Tsig.F
      exact (Settled.mapM' _ fun T _ => prf T x hx).bind (Settled.of_pure _ _)
    have clearStep : Settled z.2 (R.clearReal real (pre ++ [.input block select]))
        { cs with
          wires := cs.wires ++ [(block.points.map fun x =>
            (C.terms.map fun T => pv (R.dealing.seed T) x).foldl Tsig.xor ⟨0, 0⟩).flatMap
              bitsOfDigest]
          shadow := cs.shadow ++ [([] : List Digest).flatMap bitsOfDigest]
          circuits := cs.circuits ++ [block.circuit (select cs.pub)] } := by
      rw [Run.clearReal_append]
      refine settledPre.bind ?_
      simp only [Instr.clearStep, hfail, Bool.false_eq_true, ↓reduceIte, Instr.clear]
      refine Settled.bind (Settled.bind values
        (Settled.bind (Settled.of_pure _ ([] : List Digest)) (Settled.of_pure _ _))) ?_
      exact Settled.of_pure _ _
    refine ⟨_, clearStep, fun _ => ⟨?_, ?_, ?_, fun j a' h => ?_⟩⟩
    · rw [st]
      refine ⟨fun i hi => ?_, fun T => ?_, fun i j a' b' ha' hb' T hi hj => ?_, fun k g => ?_⟩
      · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (clean.1 i hi)
        simp [c', mapCut, hi, ha]
      · rw [supplied_mapCut, Option.isSome_map]
        exact clean.2.1 T
      · obtain ⟨_, a, ha, rfl⟩ := mapCut_some ha'
        obtain ⟨_, b, hb, rfl⟩ := mapCut_some hb'
        refine (clean.2.2.1 i j a b ha hb T hi hj).input pv block select ?_
        rw [inputWires_of_ctx (ctx i a ha) hi, inputWires_of_ctx (ctx j b hb) hj]
      · have e : deviation R.D c'.1.2 k g = deviation R.D c.1.2 k g := by
          simp only [c', deviation, total_mapCut]
          rfl
        rw [e]
        exact clean.2.2.2 k g
    · show cs.circuits ++ [block.circuit (select cs.pub)] = (s₀.blocks ++ [block]).map (·.circuit 0)
      rw [hcirc, hc]
      simp [Sym.circuits]
    · rw [st]
      exact input_correct R.D pv block select R.dealing.seed R.dealing.pair _ ctx len corrupt lw
        (fun w => sum_flatMap_bits _ _ w)
        ((input_length_flatMap_digests _).trans (by rw [List.length_map])) hcorr
    · rw [st] at h
      obtain ⟨_, a, ha, rfl⟩ := mapCut_some h
      exact hpub j a ha
  · refine ⟨cs, ?_, fun h => absurd h hfail⟩
    rw [Run.clearReal_append]
    refine settledPre.bind ?_
    have hf : cs.failed = true := by simpa using hfail
    simp only [Instr.clearStep, hf, ↓reduceIte]
    exact Settled.of_pure _ _

end Step

end ThresholdLeanXmss.Mpc
