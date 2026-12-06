module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.CheckSplit
public import ThresholdLeanXmssDkg.Proofs.Mpc.ViewLength

/-!
# The head of `check` as a sequence of phases

A phase from a cut runs one program at each live entry.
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

section Phases

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]
  (D : Coalition C) (net : NetAdversary (StreamWorld hs C) C E)

/-- The phase of `k` rounds from a cut, with the program `prog` at each live entry. -/
def cutPhase {ρ ρ' : Type} (k : ℕ) (prog : ρ → PartyM (StreamWorld hs C) C E RealSpec ρ')
    (c : (net.State × (C.Party → Option ρ)) × World hs C) :
    ProbComp ((net.State × (C.Party → Option ρ')) × World hs C) :=
  (executePhase worldRoles D net k c.1.1 fun i => (c.1.2 i).elim failure prog).run c.2

/-- A phase of a timed first part and a rest is the phase of the first part and then the phase
of the rest. -/
theorem cutPhase_bind {ρ ρ' ρ'' : Type} (a b : ℕ)
    (f : ρ → PartyM (StreamWorld hs C) C E RealSpec ρ')
    (g : ρ' → PartyM (StreamWorld hs C) C E RealSpec ρ'') (timed : ∀ e, Timed a (f e))
    (c : (net.State × (C.Party → Option ρ)) × World hs C) :
    cutPhase D net (a + b) (fun e => f e >>= g) c =ᵈ
      (cutPhase D net a f c >>= cutPhase D net b g) := by
  unfold cutPhase
  have form : (fun i => (c.1.2 i).elim failure fun e => f e >>= g) =
      fun i => (c.1.2 i).elim failure f >>= g := by
    funext i
    cases c.1.2 i with
    | none => simp only [Option.elim, failure_bind]
    | some e => rfl
  rw [form]
  refine (phaseSplit D net a b c.1.1 _ _ c.2 fun i _ => ?_).trans ?_
  · cases c.1.2 i with
    | none => exact timed_failure _
    | some e => exact timed e
  · rw [StateT.run_bind]

/-- The cut after a step that only maps each honest entry by `f`. -/
def mapEntries {ρ ρ' : Type} (f : ρ → ρ') (c : (net.State × (C.Party → Option ρ)) × World hs C) :
    (net.State × (C.Party → Option ρ')) × World hs C :=
  ((c.1.1, fun i => if i ∈ D.1 then none else (c.1.2 i).map f), c.2)

/-- A phase with a program that only maps each entry gives the mapped cut. -/
theorem cutPhase_pure {ρ ρ' : Type} (k : ℕ) (f : ρ → ρ')
    (c : (net.State × (C.Party → Option ρ)) × World hs C) :
    cutPhase D net k (fun e => pure (f e)) c = pure (mapEntries D net f c) := by
  unfold cutPhase executePhase
  rw [startSteps_done D _ (fun i => (c.1.2 i).map f), pure_bind, executeRounds_done]
  · have out : (fun i => (if i ∈ D.1 then Step.done none else Step.done ((c.1.2 i).map f) :
          Step (StreamWorld hs C) C E RealSpec ρ').output) =
        fun i => if i ∈ D.1 then none else (c.1.2 i).map f := by
      funext i
      by_cases hi : i ∈ D.1 <;> simp [hi, Step.output]
    simp only [mapEntries, StateT.run_pure, out]
  · intro i
    by_cases hi : i ∈ D.1 <;> simp [hi, Step.isDone]
  · intro i _
    cases c.1.2 i with
    | none => rfl
    | some e => rfl

private theorem cutPhase_congr {ρ ρ' : Type} (k : ℕ) (prog prog' : ρ → PartyM (StreamWorld hs C) C E RealSpec ρ')
    (c : (net.State × (C.Party → Option ρ)) × World hs C)
    (h : ∀ i e, c.1.2 i = some e → prog e = prog' e) :
    cutPhase D net k prog c = cutPhase D net k prog' c := by
  unfold cutPhase
  have form : (fun i => (c.1.2 i).elim failure prog) = fun i => (c.1.2 i).elim failure prog' := by
    funext i
    cases hc : c.1.2 i with
    | none => rfl
    | some e => exact h i e hc
  rw [form]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem timed_foldlM {ρ : Type} (k : ℕ) (step : ℕ → ρ → PartyM (StreamWorld hs C) C E RealSpec ρ)
    (timed : ∀ j e, Timed k (step j e)) :
    ∀ (l : List ℕ) (e : ρ), Timed (k * l.length) (l.foldlM (fun e j => step j e) e)
  | [], e => by
    rw [List.foldlM_nil, List.length_nil, Nat.mul_zero]
    exact timed_pure e
  | j :: l, e => by
    rw [List.foldlM_cons, List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact (timed j e).bind (fun e' => timed_foldlM k step timed l e') rfl

/-- A phase of a timed first part and a fold of timed steps is the phase of the first part and
then one phase for each step. -/
private theorem cutPhase_foldlM {ρ ρ' : Type} (a k : ℕ)
    (f : ρ → PartyM (StreamWorld hs C) C E RealSpec ρ') (timed : ∀ e, Timed a (f e))
    (step : ℕ → ρ' → PartyM (StreamWorld hs C) C E RealSpec ρ')
    (timedStep : ∀ j e, Timed k (step j e)) :
    ∀ (n : ℕ) (c : (net.State × (C.Party → Option ρ)) × World hs C),
      cutPhase D net (a + k * n) (fun e => f e >>= fun x =>
          (List.range n).foldlM (fun e j => step j e) x) c =ᵈ
        (cutPhase D net a f c >>= fun c' =>
          (List.range n).foldlM (fun c j => cutPhase D net k (step j) c) c')
  | 0, c => by
    simp only [List.range_zero, List.foldlM_nil, Nat.mul_zero, Nat.add_zero, bind_pure]
    exact EvalDistEq.rfl
  | n + 1, c => by
    have e : a + k * (n + 1) = (a + k * n) + k := by ring
    rw [e]
    simp only [List.range_succ, List.foldlM_append, List.foldlM_cons, List.foldlM_nil, bind_pure]
    have assoc : (fun e => f e >>= fun x =>
        (List.range n).foldlM (fun e j => step j e) x >>= fun y => step n y) =
        fun e => (f e >>= fun x => (List.range n).foldlM (fun e j => step j e) x) >>= step n := by
      funext e
      rw [bind_assoc]
    rw [assoc]
    refine (cutPhase_bind D net _ _ _ (step n) (fun e => ?_) c).trans ?_
    · have := (timed e).bind (fun x => timed_foldlM k step timedStep (List.range n) x) rfl
      simpa only [List.length_range, Nat.mul_comm] using this
    · refine (EvalDistEq.bind_left (cutPhase_foldlM a k f timed step timedStep n c) _).trans ?_
      simp only [bind_assoc]
      exact EvalDistEq.rfl

/-- A phase of one round from a cut is the local steps of each honest entry and then the rest of
the round, for a program of one round at each entry. -/
theorem cutPhase_oneRound {ρ₀ ρ α : Type} (fuel : ℕ)
    (prog : ρ₀ → PartyM (StreamWorld hs C) C E RealSpec α)
    (loc : ρ₀ → OracleComp (unifSpec + StreamWorld hs C) ρ) (out : ρ₀ → ρ → Mail C E)
    (post : ρ₀ → ρ → Mail C E → OracleComp (unifSpec + StreamWorld hs C) (Option α))
    (hx : ∀ e, prog e = oneRound (loc e) (out e) (post e))
    (c : (net.State × (C.Party → Option ρ₀)) × World hs C) :
    cutPhase D net (fuel + 1) prog c =
      (OverPermutation.sequenceFin (roundLocal worldRoles D (cutRound loc out post c.1.2).1) >>=
        roundRest D net loc out post c.1.1 c.1.2).run c.2 := by
  unfold roundRest cutPhase
  refine Eq.trans (congrArg
    (fun p => (executePhase worldRoles D net (fuel + 1) c.1.1 p).run c.2)
    (funext fun i => ?_ : _ = roundProgram (cutRound loc out post c.1.2).1
      (cutRound loc out post c.1.2).2.1 (cutRound loc out post c.1.2).2.2)) ?_
  · cases h : c.1.2 i <;> simp [roundProgram, cutRound, h, hx]
  · rw [executePhase_oneRound worldRoles (fun b => by simp [worldRoles])
      (fun x f => by simp [worldRoles])]

end Phases

/-- Each step transports its invariant to the next index. The fold adds the errors of the steps.
-/
private theorem transports_foldlM {α β : Type} (ε : ℝ≥0∞) (Inv : ℕ → α → β → Prop)
    (f : ℕ → α → ProbComp α) (g : ℕ → β → ProbComp β) :
    ∀ (n : ℕ), (∀ j < n, ∀ x y, Inv j x y → Transports ε (Inv (j + 1)) (f j x) (g j y)) →
      ∀ (x : α) (y : β), Inv 0 x y →
        Transports (n * ε) (Inv n) ((List.range n).foldlM (fun c j => f j c) x)
          ((List.range n).foldlM (fun c j => g j c) y)
  | 0, _, x, y, h => by
    simp only [List.range_zero, List.foldlM_nil, Nat.cast_zero, zero_mul]
    exact transports_pure _ _ _ h
  | n + 1, step, x, y, h => by
    simp only [List.range_succ, List.foldlM_append, List.foldlM_cons, List.foldlM_nil, bind_pure]
    rw [Nat.cast_succ, add_one_mul]
    exact Mpc.transports_bind _ _ (Inv n) _ _ _ _ _
      (transports_foldlM ε Inv f g n (fun j hj => step j (by omega)) x y h)
      fun x' y' h' => step n (by omega) x' y' h'

/-- The run of a fold of a stateful program, with the result and the state packed by `mk`, is the
fold of the packed steps `g`. -/
private theorem run_foldlM_pack {σ α ρ : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : α → ℕ → StateT σ m α) (mk : α × σ → ρ) (g : ρ → ℕ → m ρ)
    (hg : ∀ p j, g (mk p) j = mk <$> (f p.1 j).run p.2) :
    ∀ (l : List ℕ) (init : α) (st : σ),
      mk <$> (l.foldlM f init).run st = l.foldlM g (mk (init, st))
  | [], init, st => by simp
  | j :: l, init, st => by
    simp only [List.foldlM_cons, StateT.run_bind, map_bind, hg, bind_map_left]
    congr 1
    funext p
    exact run_foldlM_pack f mk g hg l p.1 p.2

section Head

variable [Field E] [Algebra Bit E] (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C)))
  (K : Constants C E) (N : ℕ)

/-- **Slice entry.** A live operator keeps its state before the check, the first coin, the
vectors, the claim and its run state. -/
abbrev SliceEntry (C : Committee) (P E : Type) :=
  ExecState C P × List E × (Shares C E × Shares C E × E) × RunState C

/-- An entry of the cut in the halving steps, and after the head. -/
abbrev HeadEntry (C : Committee) (P E : Type) :=
  ExecState C P × ((ℕ → E) × (ℕ → E) × E) × RunState C

/-- The vectors and the claim before the slice steps. -/
def sliceInit (s : ExecState C P) (τ : List E) : Shares C E × Shares C E × E :=
  ((fun T k => wordWeightOf K τ N k * liftedPart s.tuples (·.x) T k : Shares C E),
    liftedPart s.tuples (·.y), conv K s.ctx (claimOf K τ N (liftedPart s.tuples (·.z))) 0)

/-- Open the first coin and test its slice challenges. The same draw supplies the view comparison
weights. -/
def firstCoinAt (s : ExecState C P) : PartyM (StreamWorld hs C) C E RealSpec (SliceEntry C P E) :=
  (fun y => (s, y.1, sliceInit K N s y.1, y.2)) <$>
    (do
      let τ ← (realCheckBuildingBlocks hash K s.ctx).coin (coins N + Nat.clog 2 (viewBitsOf N))
      StateT.lift (require (∀ b < sliceBits, τ.getD b 0 ≠ 0))
      pure τ : RunM (StreamWorld hs C) C E RealSpec (List E)).run s.run

/-- The slice step reshares the products and then opens the challenge. -/
def sliceStepAt (j : ℕ) (e : SliceEntry C P E) :
    PartyM (StreamWorld hs C) C E RealSpec (SliceEntry C P E) :=
  (fun y => (e.1, e.2.1, y.1, y.2)) <$>
    (sliceStep hash K e.1.ctx (realCheckBuildingBlocks hash K e.1.ctx) e.2.1 N e.2.2.1 j).run
      e.2.2.2

/-- The local `Conv` between the slice steps and the halving steps. -/
def convAt (e : SliceEntry C P E) : HeadEntry C P E :=
  (e.1, (conv K e.1.ctx e.2.2.1.1, conv K e.1.ctx e.2.2.1.2.1, e.2.2.1.2.2), e.2.2.2)

/-- The halving step reshares the products and then opens the challenge. -/
def halvingStepAt (j : ℕ) (e : HeadEntry C P E) :
    PartyM (StreamWorld hs C) C E RealSpec (HeadEntry C P E) :=
  (fun y => (e.1, y.1, y.2)) <$>
    (halvingStep K e.1.ctx (realCheckBuildingBlocks hash K e.1.ctx) (sliceWidth N) e.2.1 j).run
      e.2.2

private theorem timed_firstCoinAt (s : ExecState C P) : Timed 1 (firstCoinAt hash K N s) :=
  timed_map _ ((((timedS_coin hash K s.ctx _).seq fun _ =>
    (timedS_lift (timed_require _)).seq fun _ => timedS_pure _).cast rfl) s.run)

private theorem timed_sliceStepAt (j : ℕ) (e : SliceEntry C P E) : Timed 2 (sliceStepAt hash K N j e) := by
  obtain ⟨s, τ, ⟨xs, ys, D'⟩, st⟩ := e
  refine timed_map _ ?_
  dsimp only [sliceStep]
  exact ((timedS_sliceReshare hash K s.ctx _ j _).seq fun _ =>
    (timedS_coin hash K s.ctx _).seq fun _ => timedS_pure _) st

private theorem timed_halvingStepAt (j : ℕ) (e : HeadEntry C P E) :
    Timed 2 (halvingStepAt hash K N j e) := by
  obtain ⟨s, ⟨A, B, D'⟩, st⟩ := e
  refine timed_map _ ?_
  dsimp only [halvingStep]
  exact ((timedS_extendMult hash K s.ctx _).seq fun _ =>
    (timedS_coin hash K s.ctx _).seq fun _ => timedS_pure _) st

/-- The head at one operator with `N` tuple bits is the first coin, the slice steps, the local
`Conv` and the halving steps. -/
private theorem checkHead_run_eq (s : ExecState C P) (count : (s.tuples.map (·.count)).sum = N) :
    (fun x => (s, x)) <$>
        (checkHead hash K s.ctx (realCheckBuildingBlocks hash K s.ctx) s.tuples).run s.run =
      firstCoinAt hash K N s >>= fun x =>
        (List.range sliceBits).foldlM (fun e j => sliceStepAt hash K N j e) x >>= fun y =>
          pure (convAt K y) >>= fun z =>
            (List.range (halvings N - sliceBits)).foldlM (fun e j => halvingStepAt hash K N j e) z := by
  subst count
  unfold checkHead
  simp only [firstCoinAt, StateT.run_bind, StateT.run_pure, map_bind,
    bind_assoc, bind_map_left, pure_bind]
  refine bind_congr fun τ => ?_
  refine bind_congr fun x => ?_
  rw [← run_foldlM_pack (sliceStep hash K s.ctx (realCheckBuildingBlocks hash K s.ctx) τ.1 _)
    (fun p => (s, τ.1, p.1, p.2)) (fun e j => sliceStepAt hash K _ j e)
    (fun _ _ => rfl), bind_map_left]
  congr 1
  funext a
  exact run_foldlM_pack (halvingStep K s.ctx (realCheckBuildingBlocks hash K s.ctx) (sliceWidth _))
    (fun p => (s, p.1, p.2)) (fun e j => halvingStepAt hash K _ j e)
    (fun _ _ => rfl) _ _ _

/-- The phase of the head from a cut where each live operator has `N` tuple bits is the phase of
the first coin, one phase for each slice step, the local `Conv` and one phase for each halving
step. -/
theorem headPhase_eq [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] (D : Coalition C)
    (net : NetAdversary (StreamWorld hs C) C E) (c : Cut C P (World hs C) net.State)
    (counts : ∀ i s, c.1.2 i = some s → (s.tuples.map (·.count)).sum = N) :
    headPhase hash K D net N c =ᵈ
      (cutPhase D net 1 (firstCoinAt hash K N) c >>= fun c₁ =>
        (List.range sliceBits).foldlM (fun c j => cutPhase D net 2 (sliceStepAt hash K N j) c)
            c₁ >>= fun c₂ =>
          cutPhase D net 0 (fun e => pure (convAt K e)) c₂ >>= fun c₃ =>
            (List.range (halvings N - sliceBits)).foldlM
              (fun c j => cutPhase D net 2 (halvingStepAt hash K N j) c) c₃) := by
  have hle : sliceBits ≤ halvings N := Nat.le_add_right _ _
  have e : 2 * halvings N + 1 = ((1 + 2 * sliceBits) + 0) + 2 * (halvings N - sliceBits) := by
    omega
  show cutPhase D net (2 * halvings N + 1) _ c =ᵈ _
  rw [cutPhase_congr D net _ _ _ c fun i s hi => checkHead_run_eq hash K N s (counts i s hi), e]
  have form : (fun s : ExecState C P => firstCoinAt hash K N s >>= fun x =>
      (List.range sliceBits).foldlM (fun e j => sliceStepAt hash K N j e) x >>= fun y =>
        pure (convAt K y) >>= fun z =>
          (List.range (halvings N - sliceBits)).foldlM (fun e j => halvingStepAt hash K N j e) z) =
      fun s => ((firstCoinAt hash K N s >>= fun x =>
        (List.range sliceBits).foldlM (fun e j => sliceStepAt hash K N j e) x) >>= fun y =>
          pure (convAt K y)) >>= fun z =>
          (List.range (halvings N - sliceBits)).foldlM (fun e j => halvingStepAt hash K N j e) z := by
    funext s
    simp only [bind_assoc]
  have timedSlices : ∀ s : ExecState C P, Timed (1 + 2 * sliceBits)
      (firstCoinAt hash K N s >>=
        fun x => (List.range sliceBits).foldlM (fun e j => sliceStepAt hash K N j e) x) := by
    intro s
    have := (timed_firstCoinAt hash K N s).bind
      (fun x => timed_foldlM 2 (sliceStepAt hash K N) (timed_sliceStepAt hash K N)
        (List.range sliceBits) x) rfl
    simpa only [List.length_range] using this
  rw [form]
  refine (cutPhase_foldlM D net _ 2 _ (fun s => (timedSlices s).bind (fun _ => timed_pure _) rfl) _
    (timed_halvingStepAt hash K N) _ c).trans ?_
  refine (EvalDistEq.bind_left (cutPhase_bind D net _ 0 _ _ timedSlices c) _).trans ?_
  refine (EvalDistEq.bind_left (EvalDistEq.bind_left (cutPhase_foldlM D net 1 2 _
    (timed_firstCoinAt hash K N) _ (timed_sliceStepAt hash K N) sliceBits c) _) _).trans ?_
  simp only [bind_assoc]
  exact EvalDistEq.rfl

end Head

section Steps

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]
  (real : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E] (K : Constants C E)
  (mode : ReshareMode) [Fintype E]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Algebra Bit E] in
/-- The errors of the first coin and of the slice and halving steps add up to `headError`. -/
private theorem headError_eq_steps (N : ℕ) :
    ENNReal.ofReal ((coins N : ℝ) / (Fintype.card E - 2) +
        (Nat.clog 2 (viewBitsOf N) : ℝ) / Fintype.card E) +
      ((sliceBits : ℝ≥0∞) * ENNReal.ofReal (2 / (Fintype.card E - 2)) +
          (0 + ((halvings N - sliceBits : ℕ) : ℝ≥0∞) *
            ENNReal.ofReal (2 / (Fintype.card E - 2)))) =
      headError (E := E) N := by
  have h0 : (0 : ℝ) ≤ Fintype.card E - 2 := by linarith [two_le_card (E := E)]
  have h2 : (0 : ℝ) ≤ 2 / (Fintype.card E - 2) := div_nonneg zero_le_two h0
  obtain ⟨m, hm⟩ : ∃ m, halvings N = sliceBits + m :=
    ⟨_, (Nat.add_sub_cancel' (Nat.le_add_right _ _)).symm⟩
  rw [zero_add, show halvings N - sliceBits = m by omega,
    ← ENNReal.ofReal_natCast sliceBits,
    ← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) h2) (mul_nonneg (Nat.cast_nonneg _) h2),
    ← ENNReal.ofReal_add (add_nonneg (div_nonneg (Nat.cast_nonneg _) h0)
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      (add_nonneg (mul_nonneg (Nat.cast_nonneg _) h2) (mul_nonneg (Nat.cast_nonneg _) h2))]
  unfold headError
  congr 1
  rw [hm]
  push_cast
  ring

/-- **Check phase contracts.** The first coin and view comparison establish the slice invariant.
Each fold charges its challenge error, conversion preserves the invariant, and the front charges
the final challenge error. The back restores the relation between runs. -/
def CheckSteps (P : Type) : Prop :=
  ∀ R : Run C P, R.Proper → ∀ (s : Sym) (pre : Program P),
    pre ++ [.check] <+: R.program → pre.symFrom Sym.start = some s →
    s.stage = .rerandomized → ∀ net₀ : NetAdversary hs C E,
      ∃ (SliceInv : ℕ → (net₀.State × (C.Party → Option (SliceEntry C P E))) × World hs C →
          (net₀.State × (C.Party → Option (SliceEntry C P E))) × World hs C → Prop)
        (HalvingInv : ℕ → HeadCut C P E (World hs C) net₀.State →
          HeadCut C P E (World hs C) net₀.State → Prop)
        (FrontRel : FrontCut C P E (World hs C) net₀.State →
          FrontCut C P E (World hs C) net₀.State → Prop),
        (∀ cL cR, Related real R pre s cL cR → ViewLengths s cL.1.2 → ViewLengths s cR.1.2 →
          Transports (ENNReal.ofReal ((coins s.tupleBits : ℝ) / (Fintype.card E - 2) +
              (Nat.clog 2 (viewBitsOf s.tupleBits) : ℝ) / Fintype.card E)) (SliceInv 0)
            (cutPhase R.D (liftNet net₀) 1 (firstCoinAt (hiddenHash real R.D) K s.tupleBits) cL)
            (cutPhase R.D (liftNet net₀) 1 (firstCoinAt (hiddenHash real R.D) K s.tupleBits) cR)) ∧
        (∀ j < sliceBits, ∀ x y, SliceInv j x y →
          Transports (ENNReal.ofReal (2 / (Fintype.card E - 2))) (SliceInv (j + 1))
            (cutPhase R.D (liftNet net₀) 2 (sliceStepAt (hiddenHash real R.D) K s.tupleBits j) x)
            (cutPhase R.D (liftNet net₀) 2 (sliceStepAt (hiddenHash real R.D) K s.tupleBits j) y)) ∧
        (∀ x y, SliceInv sliceBits x y →
          HalvingInv 0 (mapEntries R.D (liftNet net₀) (convAt K) x)
            (mapEntries R.D (liftNet net₀) (convAt K) y)) ∧
        (∀ j < halvings s.tupleBits - sliceBits, ∀ x y, HalvingInv j x y →
          Transports (ENNReal.ofReal (2 / (Fintype.card E - 2))) (HalvingInv (j + 1))
            (cutPhase R.D (liftNet net₀) 2 (halvingStepAt (hiddenHash real R.D) K s.tupleBits j) x)
            (cutPhase R.D (liftNet net₀) 2 (halvingStepAt (hiddenHash real R.D) K s.tupleBits j)
              y)) ∧
        (∀ hL hR, HalvingInv (halvings s.tupleBits - sliceBits) hL hR →
          Transports (tailError (E := E)) FrontRel
            (frontPhase (hiddenHash real R.D) K R.D (liftNet net₀) s.tupleBits hL)
            (frontPhase (hiddenHash real R.D) K R.D (liftNet net₀) s.tupleBits hR)) ∧
        ∀ b, 1 ≤ b → ∀ fL fR, FrontRel fL fR →
          Transports 0 (R.Rel real net₀.State (pre ++ [.check]))
            (backPhase K R.D (liftNet net₀) s.tupleBits b fL)
            (backPhase K R.D (liftNet net₀) s.tupleBits b fR)

/-- The steps give the three parts. -/
private theorem checkParts_of_steps (steps : CheckSteps real K (P := P)) : CheckParts real K (P := P) := by
  intro R proper s pre isPrefix symPre stage net₀
  obtain ⟨SliceInv, HalvingInv, FrontRel, first, slice, conv, halving, front,
    back⟩ := steps R proper s pre isPrefix symPre stage net₀
  refine ⟨HalvingInv (halvings s.tupleBits - sliceBits), FrontRel, fun cL cR rel lengthsL lengthsR => ?_,
    front, back⟩
  obtain ⟨-, counts⟩ := check_counts R proper pre s isPrefix symPre stage
  refine transports_of_evalDistEq
    (headPhase_eq (hiddenHash real R.D) K s.tupleBits R.D (liftNet net₀) cL
      fun i a ha => counts _ _ a (rel.scheduleL i a ha))
    (headPhase_eq (hiddenHash real R.D) K s.tupleBits R.D (liftNet net₀) cR
      fun i a ha => counts _ _ a (rel.scheduleR i a ha)) ?_
  rw [← headError_eq_steps]
  refine Mpc.transports_bind _ _ _ _ _ _ _ _ (first cL cR rel lengthsL lengthsR) fun x y hxy => ?_
  refine Mpc.transports_bind _ _ _ _ _ _ _ _
    (transports_foldlM _ SliceInv _ _ sliceBits slice x y hxy) fun x' y' h' => ?_
  rw [cutPhase_pure, cutPhase_pure]
  exact Mpc.transports_bind _ _ _ _ _ _ _ _ (transports_pure _ _ _ (conv x' y' h'))
    fun x'' y'' h'' => transports_foldlM _ HalvingInv _ _ _ halving x'' y'' h''

/-- The field `views` of `Related` gives the lengths of the views before `check`. -/
private theorem viewLengthsBeforeCheck : ViewLengthsBeforeCheck real (P := P) := by
  intro R pre s σ cL cR rel stage
  obtain ⟨len, bound, -, eL, eR⟩ := rel.views.before_check stage
  have of : ∀ st : C.Party → Option (ExecState C P),
      (∀ i a, st i = some a → ∀ T, i ∈ C.holders T → (a.run.history T).length = len T) →
        ViewLengths s st := fun st e i j a b ha hb T hi hj => by
    rw [e i a ha T hi, e j b hb T hj]
    exact ⟨rfl, (bound T).trans s.tupleCounts_sum_le⟩
  exact ⟨of _ eL, of _ eR⟩

/-- The steps give the contract of `check`. -/
theorem checkContract_of_steps (steps : CheckSteps real K (P := P)) : CheckContract real K mode P :=
  checkContract_of_parts real K mode (viewLengthsBeforeCheck real) (checkParts_of_steps real K steps)

end Steps

end ThresholdLeanXmss.Mpc
