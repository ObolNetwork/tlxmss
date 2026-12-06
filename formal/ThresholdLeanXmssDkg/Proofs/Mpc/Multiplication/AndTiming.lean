module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Timing

/-!
# The timing of `and`

Timed programs in sequence are timed with the sum of the rounds.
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

/-! ## Timed programs in sequence -/

private theorem stepTimed_done_none {α : Type} (n : ℕ) :
    StepTimed n (Step.done none : Step hs C E RealSpec α) := by
  cases n <;> trivial

private theorem stepTimed_continue {α β : Type} {k : α → PartyM hs C E RealSpec β} {b : ℕ}
    (hk : ∀ v, Timed b (k v)) :
    ∀ (a : ℕ) (st : Step hs C E RealSpec α), StepTimed a st →
      ∀ st' ∈ support (continueStep k st), StepTimed (a + b) st'
  | a, .done none, _, st', h => by
    simp only [continueStep, support_pure, Set.mem_singleton_iff] at h
    subst h
    exact stepTimed_done_none _
  | 0, .done (some v), _, st', h => by
    rw [Nat.zero_add]
    exact hk v st' h
  | _ + 1, .done (some _), ht, _, _ => ht.elim
  | 0, .wait _ _, ht, _, _ => ht.elim
  | n + 1, .wait o r, ht, st', h => by
    simp only [continueStep, support_pure, Set.mem_singleton_iff] at h
    subst h
    rw [Nat.add_right_comm]
    intro inbox st'' h''
    rw [advance_bind] at h''
    simp only [support_bind, Set.mem_iUnion] at h''
    obtain ⟨st₁, h₁, h₂⟩ := h''
    exact stepTimed_continue hk n st₁ (ht inbox st₁ h₁) st'' h₂
  | _, .call input _, _, _, _ => input.elim

/-- Timed programs in sequence. -/
theorem Timed.bind {α β : Type} {a b n : ℕ} {x : PartyM hs C E RealSpec α}
    {k : α → PartyM hs C E RealSpec β} (hx : Timed a x) (hk : ∀ v, Timed b (k v))
    (h : a + b = n) : Timed n (x >>= k) := by
  subst h
  intro st hst
  rw [advance_bind] at hst
  simp only [support_bind, Set.mem_iUnion] at hst
  obtain ⟨st₁, h₁, h₂⟩ := hst
  exact stepTimed_continue hk a st₁ (hx st₁ h₁) st h₂

/-- Mapping an operator result preserves its round count. -/
theorem timed_map {α β : Type} {n : ℕ} {x : PartyM hs C E RealSpec α} (f : α → β)
    (hx : Timed n x) : Timed n (f <$> x) := by
  rw [map_eq_bind_pure_comp]
  exact hx.bind (fun v => timed_pure _) (Nat.add_zero n)

private theorem timed_localStep {α : Type} (l : OracleComp (unifSpec + hs) α) :
    Timed 0 (localStep l : PartyM hs C E RealSpec α) := by
  rw [← bind_pure (localStep l)]
  exact timed_localStep_bind 0 l _ fun b => timed_pure b

/-- A single exchange accounts for one round. -/
theorem timed_exchange (outbox : Mail C E) :
    Timed 1 (exchange outbox : PartyM hs C E RealSpec (Mail C E)) := by
  rw [← bind_pure (exchange outbox)]
  intro st hst
  rw [advance_exchange_bind, support_pure, Set.mem_singleton_iff] at hst
  subst hst
  intro inbox st' h
  unfold exchangeResume at h
  split_ifs at h
  · rw [show advance (pure none : OracleComp (PartySpec hs C E RealSpec) (Option (Mail C E))) =
      pure (Step.done none) from rfl, support_pure, Set.mem_singleton_iff] at h
    subst h
    trivial
  · rw [show advance (pure inbox : PartyM hs C E RealSpec (Mail C E)).run =
      pure (Step.done (some inbox)) from rfl, support_pure, Set.mem_singleton_iff] at h
    subst h
    trivial

/-- A program on a state that is timed from each state. -/
def TimedS {σ α : Type} (n : ℕ) (x : StateT σ (PartyM hs C E RealSpec) α) : Prop :=
  ∀ st, Timed n (x.run st)

/-- Round counts add when stateful programs run in sequence. -/
theorem TimedS.bind {σ α β : Type} {a b n : ℕ} {x : StateT σ (PartyM hs C E RealSpec) α}
    {k : α → StateT σ (PartyM hs C E RealSpec) β} (hx : TimedS a x) (hk : ∀ v, TimedS b (k v))
    (h : a + b = n) : TimedS n (x >>= k) := fun st => by
  rw [StateT.run_bind]
  exact (hx st).bind (fun p => hk p.1 p.2) h

/-- Returning a value from the executor requires no exchange. -/
theorem timedS_pure {σ α : Type} (v : α) :
    TimedS 0 (pure v : StateT σ (PartyM hs C E RealSpec) α) := fun st => by
  rw [StateT.run_pure]
  exact timed_pure _

/-- Lifting an operator program into the executor preserves its round count. -/
theorem timedS_lift {σ α : Type} {n : ℕ} {y : PartyM hs C E RealSpec α} (hy : Timed n y) :
    TimedS n (StateT.lift y : StateT σ (PartyM hs C E RealSpec) α) := fun st => by
  rw [StateT.run_lift]
  exact hy.bind (fun v => timed_pure _) (Nat.add_zero n)

private theorem timedS_modifyGet {σ α : Type} (f : σ → α × σ) :
    TimedS 0 (modifyGet f : StateT σ (PartyM hs C E RealSpec) α) := fun st => by
  rw [StateT.run_modifyGet]
  exact timed_pure _

/-- Writing the state requires no exchange. -/
theorem timedS_set {σ : Type} (s' : σ) :
    TimedS 0 (set s' : StateT σ (PartyM hs C E RealSpec) PUnit) := fun st => by
  rw [StateT.run_set]
  exact timed_pure _

/-- Updating the state requires no exchange. -/
theorem timedS_modify {σ : Type} (f : σ → σ) :
    TimedS 0 (modify f : StateT σ (PartyM hs C E RealSpec) PUnit) := fun st => by
  simp only [modify, StateT.run_modifyGet]
  exact timed_pure _

/-- The run of a list of one instruction is timed when the instruction is timed. -/
theorem timed_runFrom_single [Field E] [Algebra Bit E] (K : Constants C E) (mode : ReshareMode)
    (hash : Hash C (OracleComp (unifSpec + hs))) (em : Option (Emulation C)) (i : Instr P)
    (a : ExecState C P) {n : ℕ} (h : Timed n ((i.exec hash K mode em).run a)) :
    Timed n ((Program.exec hash K mode em [i]).runFrom a) := by
  unfold ExecM.runFrom
  refine timed_map _ ?_
  show Timed n ((i.exec hash K mode em >>= fun _ => (pure () : ExecM hs C E P Unit)).run a)
  rw [StateT.run_bind]
  exact h.bind (fun p => by rw [StateT.run_pure]; exact timed_pure _) (Nat.add_zero n)

/-! ## The timing of `mult` -/

section Mult

variable (hash : Hash C (OracleComp (unifSpec + hs))) [fieldE : Field E] [bitAlgebra : Algebra Bit E] (K : Constants C E)
  (ctx : Context C)

/-- Drawing PRSS randomness requires no exchange. -/
theorem timedS_prssRandomness
    {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} [Field E] [Algebra Bit E]
    (ctx : Context C) {R : Type} [Zero R] (codec : Codec hs C E R) (idx count : ℕ) :
    TimedS 0 (prssRandomness (G := RealSpec) ctx codec idx count) := by
  unfold prssRandomness freshLabel
  exact (timedS_modifyGet _).bind (fun _ => (timedS_lift (timed_localStep _)).bind
    (fun _ => (timedS_lift (timed_localStep _)).bind (fun _ => timedS_pure _) rfl) rfl) rfl

/-- Resharing with supplied randomness takes one round for its exchange. -/
theorem timedS_reshare {R : Type} [Field R] (codec : Codec hs C E R) (randomness : PrssOutput C R)
    (v : ℕ → R) (count : ℕ) : TimedS 1 (reshare (G := RealSpec) K ctx codec randomness v count) := by
  unfold reshare record
  exact (timedS_lift (timed_exchange _)).bind (fun _ => (timedS_modify _).bind
    (fun _ => timedS_pure _) rfl) rfl

private theorem timedS_reshareCollector (randomness : PrssOutput C Bit) (v : ℕ → Bit) (count : ℕ) :
    TimedS 2 (reshareCollector (G := RealSpec) hash K ctx randomness v count) := by
  unfold reshareCollector record
  exact (timedS_lift (timed_exchange _)).bind (fun _ => (timedS_lift (timed_exchange _)).bind
    (fun _ => (timedS_modify _).bind (fun _ => timedS_pure _) rfl) rfl) rfl

private theorem timedS_mult (mode : ReshareMode) (x y : Shares C Bit) (count : ℕ) :
    TimedS mode.rounds ((realRunBuildingBlocks (G := RealSpec) hash K ctx mode).mult x y count) := by
  show TimedS mode.rounds (prssRandomness ctx (bitCodec hash) 0 count >>= fun r =>
    reshareWith hash K ctx mode r (mulRep K ctx x y) count)
  refine (timedS_prssRandomness ctx _ 0 count).bind (fun r => ?_) (Nat.zero_add _)
  cases mode with
  | peer => exact timedS_reshare K ctx _ r _ count
  | collector => exact timedS_reshareCollector hash K ctx r _ count

end Mult

/-! ## The depth of a static batch -/

private theorem Sym.depth_eq_of_static (s : Sym) (h : ∀ b ∈ s.blocks, b.static = true) :
    s.depth = Dkg.depth s.circuits := by
  unfold Sym.depth Sym.circuits Dkg.depth
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro b hb
  have hs := h b hb
  unfold Block.static at hs
  obtain ⟨c, hc⟩ := List.length_eq_one_iff.1 (beq_iff_eq.1 hs)
  simp [Block.circuit, hc]

/-- A static prefix starting from static blocks leaves only static blocks in the symbolic state.
-/
theorem blocks_static : ∀ (pre : Program P) (s₀ s : Sym), (∀ b ∈ s₀.blocks, b.static = true) →
    Program.static pre = true → Program.symFrom s₀ pre = some s → ∀ b ∈ s.blocks, b.static = true
  | [], s₀, s, h₀, _, h => by
    obtain rfl : s₀ = s := by simpa [Program.symFrom] using h
    exact h₀
  | i :: pre, s₀, s, h₀, hst, h => by
    simp only [Program.static, List.all_cons, Bool.and_eq_true] at hst
    cases hn : i.next s₀ with
    | none => simp [Program.symFrom, hn] at h
    | some s₁ =>
      have h' : Program.symFrom s₁ pre = some s := by simpa [Program.symFrom, hn] using h
      refine blocks_static pre s₁ s ?_ hst.2 h'
      cases i with
      | input block select =>
        simp only [Instr.next] at hn
        split_ifs at hn
        cases hn
        intro b hb
        simp only [List.mem_append, List.mem_singleton] at hb
        rcases hb with hb | rfl
        · exact h₀ b hb
        · exact hst.1
      | and =>
        simp only [Instr.next] at hn
        split_ifs at hn
        cases hn
        exact h₀
      | out =>
        simp only [Instr.next] at hn
        split_ifs at hn
        cases hn
        exact h₀
      | rerand =>
        simp only [Instr.next] at hn
        split_ifs at hn
        cases hn
        exact h₀
      | check =>
        simp only [Instr.next] at hn
        split_ifs at hn
        cases hn
        exact h₀
      | «open» store =>
        simp only [Instr.next] at hn
        split_ifs at hn
        cases hn
        intro b hb
        simp at hb
      | «public» step =>
        simp only [Instr.next] at hn
        split_ifs at hn
        cases hn
        exact h₀

/-! ## The timing of `and` -/

section And

variable [indexDecEq : DecidableEq ι] [sampleRange : ∀ t, SampleableType (hs.Range t)]
  (real : Hash C (OracleComp (unifSpec + hs))) [fieldE : Field E] [bitAlgebra : Algebra Bit E] (K : Constants C E)
  (mode : ReshareMode)

private theorem andTimed
    {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {P : Type} [DecidableEq ι]
    [∀ t, SampleableType (hs.Range t)] (real : Hash C (OracleComp (unifSpec + hs))) [Field E]
    [Algebra Bit E] (K : Constants C E) (mode : ReshareMode) : InstrTimed real K mode (.and : Instr P) := by
  intro R proper pre s s' isPrefix symPre _ em j keys a sched
  have static : ∀ b ∈ s.blocks, b.static = true := by
    obtain ⟨t, ht⟩ := isPrefix
    have hp := proper.1
    rw [← ht] at hp
    simp only [Program.static, List.all_append, Bool.and_eq_true] at hp
    exact blocks_static pre Sym.start s (by simp [Sym.start]) hp.1.1 symPre
  have hdepth : s.depth = Dkg.depth a.circuits := by
    rw [Sym.depth_eq_of_static s static, Scheduled.circuits sched]
  have hlayer : a.layer = s.layers := sched.2.2.2.1
  rw [show Instr.rounds mode s (Instr.and : Instr P) =
    if s.layers < s.depth then mode.rounds else 0 from rfl]
  refine timed_runFrom_single K mode _ em _ a ?_
  simp only [Instr.exec]
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  dsimp only
  rw [hdepth, ← hlayer]
  split_ifs with hl
  · exact (TimedS.bind (timedS_lift (timedS_mult _ K _ mode _ _ _ a.run))
      (fun p => by rcases p with ⟨z, run⟩; exact timedS_set _) (Nat.add_zero _)) a
  · exact timedS_set _ a

/-- The timing of each instruction from the timing of `check`. -/
theorem instrTiming_of_check (check : InstrTimed real K mode (.check : Instr P)) :
    InstrTiming real K mode P := by
  refine instrTiming_of_timed real K mode fun i => ?_
  cases i with
  | input block select => exact inputTimed real K mode block select
  | and => exact andTimed real K mode
  | out => exact outTimed real K mode
  | rerand => exact rerandTimed real K mode
  | check => exact check
  | «open» store => exact openTimed real K mode store
  | «public» step => exact publicTimed real K mode step

end And

end ThresholdLeanXmss.Mpc
