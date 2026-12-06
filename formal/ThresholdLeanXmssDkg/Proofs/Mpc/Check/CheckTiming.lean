module

public import Mathlib.Data.List.GetD
public import ThresholdLeanXmssDkg.Proofs.Mpc.Multiplication.AndTiming

/-!
# Round counts of the check

Each fold uses a reshare round and a coin round. The first slice reshare carries the view
comparison in the same frame.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {P : Type}

/-! ## The rules of timed programs on a state -/

/-- The round counts of successive state computations add. -/
theorem TimedS.seq {σ α β : Type} {a b : ℕ} {x : StateT σ (PartyM hs C E RealSpec) α}
    {k : α → StateT σ (PartyM hs C E RealSpec) β} (hx : TimedS a x) (hk : ∀ v, TimedS b (k v)) :
    TimedS (a + b) (x >>= k) :=
  hx.bind hk rfl

/-- Equal round counts give the same timing predicate. -/
theorem TimedS.cast {σ α : Type} {n m : ℕ} {x : StateT σ (PartyM hs C E RealSpec) α}
    (hx : TimedS n x) (h : n = m) : TimedS m x := h ▸ hx

/-- A local test takes no communication round. -/
theorem timed_require (c : Prop) : Timed 0 (require c : PartyM hs C E RealSpec Unit) := by
  unfold require
  split_ifs
  · exact timed_pure _
  · exact timed_failure _

private theorem timedS_get {σ : Type} : TimedS 0 (get : StateT σ (PartyM hs C E RealSpec) σ) := fun st => by
  rw [StateT.run_get]
  exact timed_pure _

/-- A fold with a fixed round count per entry takes that many rounds times the list length. -/
theorem timedS_foldlM {σ α β : Type} (f : α → β → StateT σ (PartyM hs C E RealSpec) α) (r : ℕ)
    (h : ∀ acc b, TimedS r (f acc b)) :
    ∀ (l : List β) (init : α), TimedS (l.length * r) (l.foldlM f init)
  | [], init => by
    rw [List.foldlM_nil, List.length_nil, Nat.zero_mul]
    exact timedS_pure init
  | b :: l, init => by
    rw [List.foldlM_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact (h init b).seq fun acc => timedS_foldlM f r h l acc

/-! ## The timing of the steps of the check -/

section Steps

variable (hash : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E] (K : Constants C E)
  (ctx : Context C)

private theorem timed_openSh (v : ℕ → E) (count : ℕ) :
    Timed 1 (openSh (hs := hs) (G := RealSpec) K ctx v count) := by
  unfold openSh
  dsimp only
  exact (timed_exchange _).bind (fun _ => (timed_require _).bind (fun _ => timed_pure _) rfl) rfl

/-- Drawing a coin takes one round to open its shares. -/
theorem timedS_coin (count : ℕ) :
    TimedS 1 ((realCheckBuildingBlocks (G := RealSpec) hash K ctx).coin count) := by
  dsimp only [realCheckBuildingBlocks]
  refine (timedS_prssRandomness ctx _ 1 count).bind (fun r => ?_) (Nat.zero_add 1)
  unfold coinWith
  exact (timedS_lift (timed_openSh K ctx _ _)).bind (fun _ => timedS_pure _) rfl

/-- Resharing the products takes one round to exchange shares. -/
theorem timedS_extendMult (products : List (Product C E)) :
    TimedS 1 ((realCheckBuildingBlocks (G := RealSpec) hash K ctx).extendMult products) := by
  dsimp only [realCheckBuildingBlocks]
  exact (timedS_prssRandomness ctx _ 0 _).bind (fun r => timedS_reshare K ctx _ r _ _)
    (Nat.zero_add 1)

/-- The operators draw shared random elements locally. -/
theorem timedS_randElements (count : ℕ) :
    TimedS 0 ((realCheckBuildingBlocks (G := RealSpec) hash K ctx).randElements count) := by
  dsimp only [realCheckBuildingBlocks]
  exact timedS_prssRandomness ctx _ 1 count

/-- Comparing views and resharing products use the same round. -/
theorem timedS_compareMult {d : ℕ} (r : Fin d → E) (products : List (Product C E)) :
    TimedS 1 (compareMult hash K ctx r products) := by
  unfold compareMult reshareExtra record
  exact (timedS_get.seq fun _ => (timedS_prssRandomness ctx _ 0 _).seq fun _ =>
    ((timedS_lift (timed_exchange _)).seq fun _ => (timedS_modify _).seq fun _ =>
      timedS_pure _).seq fun _ => (timedS_lift (timed_require _)).seq fun _ => timedS_pure _).cast
    rfl

/-- The first slice reshare compares the views in its own frame, so each slice reshare uses the
same round count. -/
theorem timedS_sliceReshare {d : ℕ} (r : Fin d → E) (j : ℕ) (products : List (Product C E)) :
    TimedS 1 (if j = 0 then compareMult hash K ctx r products
      else (realCheckBuildingBlocks hash K ctx).extendMult products) := by
  split_ifs
  · exact timedS_compareMult hash K ctx r products
  · exact timedS_extendMult hash K ctx products

private theorem timedS_checkViews (tuples : List (Tuple C)) (h : (tuples.map (·.count)).sum ≠ 0) :
    TimedS (2 * halvings (tuples.map (·.count)).sum + 4)
      (checkViews hash K ctx (realCheckBuildingBlocks hash K ctx) tuples) := by
  have hs : sliceBits ≤ halvings (tuples.map (·.count)).sum := Nat.le_add_right _ _
  unfold checkViews
  dsimp only
  simp only [h, ↓reduceIte]
  rw [show 2 * halvings (tuples.map (·.count)).sum + 4 = 1 + (0 + ((List.range sliceBits).length * 2 +
      ((List.range (halvings (tuples.map (·.count)).sum - sliceBits)).length * 2 +
        (0 + (1 + (1 + (0 + (1 + 0)))))))) by simp only [List.length_range]; omega]
  apply (timedS_coin hash K ctx _).seq
  intro τ
  apply (timedS_lift (timed_require _)).seq
  intro _
  refine (timedS_foldlM _ 2 (fun acc j => ?_) _ _).seq ?_
  · obtain ⟨xs, ys, D⟩ := acc
    exact (timedS_sliceReshare hash K ctx _ j _).seq fun _ =>
      (timedS_coin hash K ctx _).seq fun _ => timedS_pure _
  intro p
  apply (timedS_foldlM _ 2 (fun acc j => (timedS_extendMult hash K ctx _).seq fun _ =>
    (timedS_coin hash K ctx _).seq fun _ => timedS_pure _) _ _).seq
  intro p'
  exact (timedS_randElements hash K ctx _).seq fun _ =>
    (timedS_extendMult hash K ctx _).seq fun _ =>
      (timedS_coin hash K ctx _).seq fun _ =>
        (timedS_lift (timed_require _)).seq fun _ =>
          (timedS_lift (timed_openSh K ctx _ _)).seq fun _ => timedS_lift (timed_require _)

end Steps

/-! ## The tuple bits of a static batch -/

private theorem foldlMax_le : ∀ (l : List ℕ) (a : ℕ), a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a
  | [], a => by simp
  | y :: l, a => by
    obtain ⟨h₁, h₂⟩ := foldlMax_le l (max a y)
    simp only [List.foldl_cons, List.mem_cons]
    refine ⟨le_trans (le_max_left a y) h₁, ?_⟩
    rintro x (rfl | hx)
    · exact le_trans (le_max_right a x) h₁
    · exact h₂ x hx

private theorem layerGates_length (cs : List Circuit) (l : ℕ) :
    (layerGates cs l).length = (cs.map fun c => (c.layers.getD l []).length).sum := by
  unfold layerGates
  rw [List.length_flatMap]
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, List.length_map]
    congr 1
    rw [← ih, List.zipIdx_eq_map_add]
    simp [Function.comp_def]

private theorem circuitOutputs_length (cs : List Circuit) :
    (circuitOutputs cs).length = (cs.map fun c => c.outputs.length).sum := by
  unfold circuitOutputs
  rw [List.length_flatMap]
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, List.length_map]
    congr 1
    rw [← ih, List.zipIdx_eq_map_add]
    simp [Function.comp_def]

private theorem sum_range_min (g : ℕ → ℕ) (d : ℕ) (h : ∀ l, d ≤ l → g l = 0) :
    ∀ L, ((List.range L).map g).sum = ((List.range (min L d)).map g).sum
  | 0 => by simp
  | L + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_range_min g d h L]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    by_cases hL : L < d
    · rw [min_eq_left (by omega : L + 1 ≤ d), min_eq_left (by omega : L ≤ d), List.range_succ]
      simp
    · rw [h L (by omega), min_eq_right (by omega : d ≤ L + 1), min_eq_right (by omega : d ≤ L)]
      simp

/-- For static rerandomized blocks, the sum of the tuple counts equals the tuple bit count. -/
theorem tupleCounts_sum (s : Sym) (static : ∀ b ∈ s.blocks, b.static = true)
    (stage : s.stage = .rerandomized) : s.tupleCounts.sum = s.tupleBits := by
  have hb : ∀ b ∈ s.blocks, ∃ c, b.menu = [c] := fun b hb =>
    List.length_eq_one_iff.1 (beq_iff_eq.1 (static b hb))
  have gates : ∀ l, (s.blocks.map (·.gatesAt l)).sum = (layerGates s.circuits l).length := by
    intro l
    rw [layerGates_length, Sym.circuits, List.map_map]
    congr 1
    apply List.map_congr_left
    intro b hmem
    obtain ⟨c, hc⟩ := hb b hmem
    simp [Block.gatesAt, Block.circuit, hc]
  have outs : (s.blocks.map Block.outputs).sum = (circuitOutputs s.circuits).length := by
    rw [circuitOutputs_length, Sym.circuits, List.map_map]
    congr 1
    apply List.map_congr_left
    intro b hmem
    obtain ⟨c, hc⟩ := hb b hmem
    simp [Block.outputs, Block.circuit, hc]
  have beyond : ∀ l, Dkg.depth s.circuits ≤ l → (layerGates s.circuits l).length = 0 := by
    intro l hl
    rw [layerGates_length, List.sum_eq_zero_iff]
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    have hle : c.layers.length ≤ Dkg.depth s.circuits :=
      (foldlMax_le _ 0).2 _ (List.mem_map.2 ⟨c, hc, rfl⟩)
    rw [List.getD_eq_default _ _ (by omega)]
    rfl
  unfold Sym.tupleCounts Sym.tupleBits
  simp only [stage, true_or, ↓reduceIte]
  rw [List.sum_append, List.sum_singleton, outs]
  congr 1
  simp only [gates]
  rw [sum_range_min (fun l => (layerGates s.circuits l).length) (Dkg.depth s.circuits) beyond
    s.layers]

/-- Symbolic execution preserves well-formed blocks and keeps a block in each active stage. -/
theorem symFrom_wellFormed : ∀ (pre : Program P) (s₀ s : Sym),
    (∀ b ∈ s₀.blocks, b.wellFormed = true) → (s₀.stage ≠ .idle → s₀.blocks ≠ []) →
    Program.symFrom s₀ pre = some s →
      (∀ b ∈ s.blocks, b.wellFormed = true) ∧ (s.stage ≠ .idle → s.blocks ≠ [])
  | [], s₀, s, h₀, hn₀, h => by
    obtain rfl : s₀ = s := by simpa [Program.symFrom] using h
    exact ⟨h₀, hn₀⟩
  | i :: pre, s₀, s, h₀, hn₀, h => by
    cases hn : i.next s₀ with
    | none => simp [Program.symFrom, hn] at h
    | some s₁ =>
      have h' : Program.symFrom s₁ pre = some s := by simpa [Program.symFrom, hn] using h
      refine symFrom_wellFormed pre s₁ s ?_ ?_ h' <;>
      cases i <;> simp only [Instr.next] at hn <;> split_ifs at hn with hc <;> cases hn <;>
        simp_all <;>
        first
        | (rintro b (hb | rfl) <;> simp_all)
        | (rcases hc with hc | hc <;> simp_all)

/-- A nonempty list of well-formed blocks contains tuple bits. -/
theorem tupleBits_ne_zero (s : Sym) (wf : ∀ b ∈ s.blocks, b.wellFormed = true)
    (ne : s.blocks ≠ []) : s.tupleBits ≠ 0 := by
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil s.blocks ne
  have hw := wf b hb
  simp only [Block.wellFormed, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, decide_eq_true_eq] at hw
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil b.menu hw.1
  have hpos : 0 < b.outputs :=
    lt_of_lt_of_le (hw.2 c hc) ((foldlMax_le _ 0).2 _ (List.mem_map.2 ⟨c, hc, rfl⟩))
  have hle : b.outputs ≤ (s.blocks.map Block.outputs).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨b, hb, rfl⟩)
  unfold Sym.tupleBits
  omega

/-! ## The timing of `check` -/

section Check

variable [indexDecEq : DecidableEq ι] [sampleRange : ∀ t, SampleableType (hs.Range t)]
  (real : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E] (K : Constants C E)
  (mode : ReshareMode)

private theorem checkTimed
    {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {P : Type} [DecidableEq ι]
    [∀ t, SampleableType (hs.Range t)] (real : Hash C (OracleComp (unifSpec + hs))) [Field E]
    [Algebra Bit E] (K : Constants C E) (mode : ReshareMode) : InstrTimed real K mode (.check : Instr P) := by
  intro R proper pre s s' isPrefix symPre next em j keys a sched
  have static : ∀ b ∈ s.blocks, b.static = true := by
    obtain ⟨t, ht⟩ := isPrefix
    have hp := proper.1
    rw [← ht] at hp
    simp only [Program.static, List.all_append, Bool.and_eq_true] at hp
    exact blocks_static pre Sym.start s (by simp [Sym.start]) hp.1.1 symPre
  have stage : s.stage = .rerandomized := by
    simp only [Instr.next] at next
    split_ifs at next with hc
    exact hc
  obtain ⟨wf, ne⟩ := symFrom_wellFormed pre Sym.start s (by simp [Sym.start])
    (by simp [Sym.start]) symPre
  have hcount : (a.tuples.map (·.count)).sum = s.tupleBits := by
    rw [sched.2.2.2.2.1]
    exact tupleCounts_sum s static stage
  have hpos : (a.tuples.map (·.count)).sum ≠ 0 := by
    rw [hcount]
    exact tupleBits_ne_zero s wf (ne (by rw [stage]; exact fun h => Stage.noConfusion h))
  rw [show Instr.rounds mode s (Instr.check : Instr P) = 2 * halvings s.tupleBits + 4 from rfl,
    ← hcount]
  refine timed_runFrom_single K mode _ em _ a ?_
  simp only [Instr.exec]
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  dsimp only
  exact (TimedS.bind (timedS_lift (timedS_checkViews _ K _ a.tuples hpos a.run))
    (fun p => timedS_set _) (Nat.add_zero _)) a

/-- The timing of each instruction of a proper run. -/
theorem instrTiming : InstrTiming real K mode P :=
  instrTiming_of_check real K mode (checkTimed real K mode)

/-- The sequence rule for the frame of a proper run. -/
private theorem Run.seqRule (R : Run C P) (proper : R.Proper) :
    (R.frame real (E := E)).SeqRule (hiddenHash real R.D) K mode :=
  Run.seqRule_of_timing real K mode phaseSplit (instrTiming real K mode) R proper

variable [Fintype E]

/-- For a proper run, the instruction contracts give program emulation with error
`Program.emulationError`. -/
theorem Run.emulates_of_contracts (input : InputContract real K mode P)
    (and : AndContract real K mode P) (out : OutContract real K mode P)
    (rerand : RerandContract real K mode P) (check : CheckContract real K mode P)
    («open» : OpenContract real K mode P) («public» : PublicContract real K mode P) (R : Run C P)
    (proper : R.Proper) :
    (R.frame real (E := E)).Emulates (hiddenHash real R.D) K mode Sym.start [] R.program
      (Program.emulationError E R.program) :=
  Frame.emulates_of_contracts (hiddenHash real R.D) K mode (R.frame real)
    (fun s i => i.emulationError E s) (Run.nilRule real K mode R) (Run.seqRule real K mode R proper)
    (Run.contract_of_contracts real K mode input and out rerand check «open» «public» R proper)
    R.program Sym.start [] (fun i _ => i.admissible_true) proper.allowed

end Check

end ThresholdLeanXmss.Mpc
