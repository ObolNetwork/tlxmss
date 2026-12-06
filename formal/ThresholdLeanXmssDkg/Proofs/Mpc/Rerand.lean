module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Round

/-!
# Rerandomization in one round

The program of `rerand` at one operator is a program of one round, so its phase has the normal form
of one round.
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

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {P : Type}

/-- The local steps of two computations, one after the other. -/
theorem localStep_bind {β γ : Type} (x : OracleComp (unifSpec + hs) β)
    (f : β → OracleComp (unifSpec + hs) γ) :
    (localStep (x >>= f) : PartyM hs C E RealSpec γ) = localStep x >>= fun a => localStep (f a) := by
  simp [localStep]

/-- A local step with no call. -/
theorem localStep_pure {β : Type} (b : β) :
    (localStep (pure b) : PartyM hs C E RealSpec β) = pure b := by
  simp [localStep]

/-- A program that ends with a value. -/
theorem optionT_mk_pure_some {m : Type → Type} [Monad m] {β : Type} (b : β) :
    (OptionT.mk (pure (some b)) : OptionT m β) = pure b := rfl

section Rerand

variable (hash : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E]
  (K : Constants C E)

/-- At label `ρ`, an operator draws a stream for each held term and each pair. -/
def rerandDraws (ctx : Context C) (ρ count : ℕ) : OracleComp (unifSpec + hs) (PrssOutput C Bit) := do
  let r ← C.terms.mapM fun T =>
    if ctx.self ∈ C.holders T then
      (bitCodec (E := E) hash).draw (.term T) (ctx.prss.term T) ρ 0 count
    else pure fun _ => 0
  let Z ← C.parties.mapM fun j =>
    if h : j = ctx.self then pure fun _ => 0
    else (bitCodec (E := E) hash).draw (.pair (C.pairOf ctx.self j (Ne.symm h))) (ctx.prss.pair j)
      ρ 0 count
  pure (fun T => r.getD (C.terms.idxOf T) fun _ => 0, fun j => Z.getD j.val fun _ => 0)

/-- The value `u_i` that operator `i` sends in the reshare of `rerand`. -/
def rerandU (s : ExecState C P) (rz : PrssOutput C Bit) : ℕ → Bit := fun g =>
  ownerSum K s.ctx s.pending.1 g + ∑ j ∈ Finset.univ.erase s.ctx.self, rz.2 j g +
    ∑ T ∈ Finset.univ.filter (fun T => T ∉ filledTerms K ∧ K.owner T = s.ctx.self), rz.1 T g

/-- Operator `i` sends `u_i` to the other holders of the term it fills. -/
def rerandOut (s : ExecState C P) (rz : PrssOutput C Bit) : Mail C E := fun j =>
  if j ≠ s.ctx.self ∧ j ∈ C.holders (K.filled s.ctx.self) then
    some ((bitCodec (E := E) hash).pack (vector s.pending.2 (rerandU K s rz)))
  else none

/-- The new output sharing of `rerand` at one operator. -/
def rerandZ (s : ExecState C P) (rz : PrssOutput C Bit) (inbox : Mail C E) : Shares C Bit :=
  fun T g =>
    if s.ctx.self ∉ C.holders T ∨ s.pending.2 ≤ g then 0
    else if T ∈ filledTerms K then
      ∑ j ∈ Finset.univ.filter (K.filled · = T),
        if j = s.ctx.self then rerandU K s rz g else (bitCodec (E := E) hash).unpack (inbox j) g
    else rz.1 T g

/-- The state of an operator after `rerand`. -/
def rerandState (s : ExecState C P) (rz : PrssOutput C Bit) (inbox : Mail C E) :
    ExecState C P :=
  { s with
    tuples := s.tuples ++
      [(⟨s.pending.1, one K, rerandZ hash K s rz inbox, s.pending.2, .peer⟩ : Tuple C)]
    pending := (rerandZ hash K s rz inbox, s.pending.2)
    run := ⟨fun T => if s.ctx.self ∈ C.holders T then
        s.run.history T ++ ((List.range s.pending.2).filter fun g =>
          (filler K .peer T g).isSome).flatMap
          ((bitCodec (E := E) hash).toBits ∘ rerandZ hash K s rz inbox T)
      else s.run.history T, s.run.label + 1, s.run.tag⟩ }

/-- `rerand` at one operator is a program of one round. -/
theorem exec_rerand (mode : ReshareMode) (em : Option (Emulation C)) (s : ExecState C P) :
    (Program.exec hash K mode em ([.rerand] : Program P)).runFrom s =
      oneRound (rerandDraws (E := E) hash s.ctx s.run.label s.pending.2) (rerandOut hash K s)
        (fun rz inbox => pure (some (rerandState hash K s rz inbox))) := by
  unfold oneRound rerandDraws rerandState rerandOut rerandZ rerandU
  simp only [localStep_bind, localStep_pure, bind_assoc, pure_bind]
  simp [Program.exec, Instr.exec, ExecM.runFrom, party, realRunBuildingBlocks, prssRandomness,
    freshLabel, reshare, record, optionT_mk_pure_some]

end Rerand

/-- Rerandomization draws the honest streams, calls the adversary on the coalition's messages
and updates the honest states. -/
theorem phase_rerand [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E]
    [Algebra Bit E] (real : Hash C (OracleComp (unifSpec + hs))) (K : Constants C E)
    (mode : ReshareMode) (em : Option (Emulation C)) (D : Coalition C)
    (net : NetAdversary (StreamWorld hs C) C E) (fuel : ℕ)
    (c : Cut C P (World hs C) net.State) :
    phase worldRoles D net (fuel + 1)
        (Program.exec (hiddenHash real D) K mode em ([.rerand] : Program P)) c =
      (roundForm D net
        (fun s => rerandDraws (E := E) (hiddenHash real D) s.ctx s.run.label s.pending.2)
        (rerandOut (hiddenHash real D) K)
        (fun s rz inbox => pure (some (rerandState (hiddenHash real D) K s rz inbox)))
        c.1.1 c.1.2).run c.2 :=
  phase_oneRound D net fuel _ _ _ _ (exec_rerand (hiddenHash real D) K mode em) c

/-! ## The coupling of one stream value -/

/-- A uniform value and a uniform value plus a pad. -/
private theorem transports_uniform_add {α : Type} [AddGroup α] [SampleableType α] (pad : α) :
    Transports 0 (fun a b : α => a = b + pad) ($ᵗ α) ($ᵗ α) := by
  intro p q hpq
  rw [add_zero, ← SampleableType.prEvent_uniformSample_comp_of_bijective
    (AddGroup.addRight_bijective pad) p]
  exact prEvent_mono _ _ _ fun b hb => hpq (b + pad) b rfl hb

/-- The images of two computations that transport a relation. -/
theorem transports_map_map {α β α' β' : Type} {ε : ℝ≥0∞} {R : α → β → Prop} {x : ProbComp α}
    {y : ProbComp β} (h : Transports ε R x y) (f : α → α') (g : β → β') :
    Transports ε (fun a b => ∃ a₀ b₀, R a₀ b₀ ∧ a = f a₀ ∧ b = g b₀) (f <$> x) (g <$> y) := by
  intro p q hpq
  rw [prEvent_map, prEvent_map]
  exact h (p ∘ f) (q ∘ g) fun a b hab hp => hpq (f a) (g b) ⟨a, b, hab, rfl, rfl⟩ hp

/-- The one-time pad of one stream value. A new stream input `x` of the real run and a new stream
input `x'` of the emulated run get values that differ by the pad, and each cache gets its
value. -/
theorem transports_stream_fresh (cacheL cacheR : (StreamInput C →ₒ Bit).QueryCache)
    (x x' : StreamInput C) (hL : cacheL x = none) (hR : cacheR x' = none) (pad : Bit) :
    Transports 0
      (fun a b => a.1 = b.1 + pad ∧ a.2 = cacheL.cacheQuery x a.1 ∧ b.2 = cacheR.cacheQuery x' b.1)
      (((StreamInput C →ₒ Bit).randomOracle x).run cacheL)
      (((StreamInput C →ₒ Bit).randomOracle x').run cacheR) := by
  rw [QueryImpl.withCaching_run_none _ hL, QueryImpl.withCaching_run_none _ hR]
  refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_
    (transports_map_map (transports_uniform_add pad) _ _)
  rintro a b ⟨a₀, b₀, h, rfl, rfl⟩
  exact ⟨h, rfl, rfl⟩

/-! ## The coupling of a sequence of steps -/

/-- The sequence rule of `Transports` for two computations with a state. -/
theorem transports_bind_run {WL WR α β γ δ : Type} {ε ε' : ℝ≥0∞} {R : α × WL → β × WR → Prop}
    {S : γ × WL → δ × WR → Prop} {x : StateT WL ProbComp α} {y : StateT WR ProbComp β}
    {f : α → StateT WL ProbComp γ} {g : β → StateT WR ProbComp δ} {wL : WL} {wR : WR}
    (h : Transports ε R (x.run wL) (y.run wR))
    (h' : ∀ a b, R a b → Transports ε' S ((f a.1).run a.2) ((g b.1).run b.2)) :
    Transports (ε + ε') S ((x >>= f).run wL) ((y >>= g).run wR) := by
  rw [StateT.run_bind, StateT.run_bind]
  exact ThresholdLeanXmss.Mpc.transports_bind _ _ _ _ _ _ _ _ h h'

/-- The coupling of the steps of the operators, one after the other. When the step of each
operator keeps the relation `J` of the two worlds and gives results with `Q`, the steps of all
operators keep `J` and give `Q` at each operator. -/
theorem transports_sequenceFin {WL WR α β : Type} (J : WL → WR → Prop) :
    ∀ {n : ℕ} (X : Fin n → StateT WL ProbComp α) (Y : Fin n → StateT WR ProbComp β)
      (Q : Fin n → α → β → Prop),
      (∀ i wL wR, J wL wR →
        Transports 0 (fun a b => Q i a.1 b.1 ∧ J a.2 b.2) ((X i).run wL) ((Y i).run wR)) →
      ∀ wL wR, J wL wR →
        Transports 0 (fun a b => (∀ i, Q i (a.1 i) (b.1 i)) ∧ J a.2 b.2)
          ((OverPermutation.sequenceFin X).run wL) ((OverPermutation.sequenceFin Y).run wR)
  | 0, X, Y, Q, _, wL, wR, hJ => by
      simp only [OverPermutation.sequenceFin, StateT.run_pure]
      exact transports_pure _ _ _ ⟨fun i => i.elim0, hJ⟩
  | n + 1, X, Y, Q, h, wL, wR, hJ => by
      simp only [OverPermutation.sequenceFin]
      have step := transports_bind_run
        (S := fun (a : (Fin (n + 1) → α) × WL) (b : (Fin (n + 1) → β) × WR) =>
          (∀ i, Q i (a.1 i) (b.1 i)) ∧ J a.2 b.2)
        (f := fun head => OverPermutation.sequenceFin (fun i : Fin n => X i.succ) >>= fun tail =>
          pure (Fin.cases head tail : Fin (n + 1) → α))
        (g := fun head => OverPermutation.sequenceFin (fun i : Fin n => Y i.succ) >>= fun tail =>
          pure (Fin.cases head tail : Fin (n + 1) → β))
        (h 0 wL wR hJ) (ε' := 0) fun a b hab => by
          have rest := transports_bind_run (ε := 0) (ε' := 0)
            (S := fun (a' : (Fin (n + 1) → α) × WL) (b' : (Fin (n + 1) → β) × WR) =>
              (∀ i, Q i (a'.1 i) (b'.1 i)) ∧ J a'.2 b'.2)
            (f := fun tail => pure (Fin.cases a.1 tail : Fin (n + 1) → α))
            (g := fun tail => pure (Fin.cases b.1 tail : Fin (n + 1) → β))
            (transports_sequenceFin J (fun i : Fin n => X i.succ) (fun i : Fin n => Y i.succ)
              (fun i => Q i.succ) (fun i wL wR hJ => h i.succ wL wR hJ) a.2 b.2 hab.2)
            fun a' b' hab' => by
              simp only [StateT.run_pure]
              refine transports_pure _ _ _ ⟨fun i => ?_, hab'.2⟩
              cases i using Fin.cases with
              | zero => exact hab.1
              | succ i => exact hab'.1 i
          simpa using rest
      simpa using step

/-! ## The two steps of rerandomization -/

section Rerandomization

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [finiteField : Fintype E] [Algebra Bit E]
  (real : Hash C (OracleComp (unifSpec + hs))) (K : Constants C E) (mode : ReshareMode)

/-- The PRSS draws of each honest operator of a cut in the phase of `rerand`. -/
def rerandLocals (D : Coalition C) (st : C.Party → Option (ExecState C P)) :
    StateT (World hs C) ProbComp (C.Party → Option (PrssOutput C Bit)) :=
  OverPermutation.sequenceFin (roundLocal worldRoles D (cutRound
    (fun s => rerandDraws (E := E) (hiddenHash real D) s.ctx s.run.label s.pending.2)
    (rerandOut (hiddenHash real D) K)
    (fun s rz inbox => pure (some (rerandState (hiddenHash real D) K s rz inbox))) st).1)

/-- After the draws, the adversary receives the coalition's messages and the honest operators
update their states. -/
def rerandRest (D : Coalition C) (net : NetAdversary (StreamWorld hs C) C E)
    (c : Cut C P (World hs C) net.State) (rs : C.Party → Option (PrssOutput C Bit)) :
    StateT (World hs C) ProbComp (net.State × (C.Party → Option (ExecState C P))) :=
  roundRest D net
    (fun s => rerandDraws (E := E) (hiddenHash real D) s.ctx s.run.label s.pending.2)
    (rerandOut (hiddenHash real D) K)
    (fun s rz inbox => pure (some (rerandState (hiddenHash real D) K s rz inbox))) c.1.1 c.1.2 rs

/-- If the coupled draws establish `Mid` and the rest of the round carries `Mid` to the final
relation, the entire rerandomization phase preserves the relation. -/
theorem rerand_of_steps
    {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {P : Type} [DecidableEq ι]
    [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [Algebra Bit E]
    (real : Hash C (OracleComp (unifSpec + hs))) (K : Constants C E) (mode : ReshareMode) (R : Run C P) (pre : Program P) (net : NetAdversary (StreamWorld hs C) C E)
    (fuel : ℕ) (cL cR : Cut C P (World hs C) net.State)
    (Mid : (C.Party → Option (PrssOutput C Bit)) × World hs C →
      (C.Party → Option (PrssOutput C Bit)) × World hs C → Prop)
    (draws : Transports 0 Mid ((rerandLocals (E := E) real K R.D cL.1.2).run cL.2)
      ((rerandLocals (E := E) real K R.D cR.1.2).run cR.2))
    (rest : ∀ a b, Mid a b → Transports 0 (R.Rel real net.State (pre ++ [.rerand]))
      ((rerandRest real K R.D net cL a.1).run a.2) ((rerandRest real K R.D net cR b.1).run b.2)) :
    Transports 0 (R.Rel real net.State (pre ++ [.rerand]))
      (phase worldRoles R.D net (fuel + 1)
        (Program.exec (hiddenHash real R.D) K mode none ([.rerand] : Program P)) cL)
      (phase worldRoles R.D net (fuel + 1)
        (Program.exec (hiddenHash real R.D) K mode (some ⟨R.D, R.shifts⟩) ([.rerand] : Program P))
        cR) := by
  rw [phase_rerand, phase_rerand]
  have h := transports_bind_run draws rest
  rw [zero_add] at h
  exact h

end Rerandomization

end ThresholdLeanXmss.Mpc
