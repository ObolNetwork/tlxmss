module

public import ThresholdLeanXmssDkg.Proofs.Mpc.RunKeys
public import ThresholdLeanXmssDkg.Proofs.Mpc.Multiplication.AndAfter
public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.CheckPhase

/-!
# The stream calls of a run stay in its window

Each instruction calls the stream oracle only at its own round labels, on each answer, and it keeps
the schedule.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E P : Type}

/-! ## Calls and results on each answer -/

/-- **Reachability**. After any sequence of answers, each query satisfies the query predicate
and each result satisfies the result predicate. -/
def Reach {κ : Type} {spec : OracleSpec κ} (Pq : κ → Prop) {α : Type} (Q : α → Prop) :
    OracleComp spec α → Prop
  | .pure a => Q a
  | .liftBind q k => Pq q ∧ ∀ u, Reach Pq Q (k u)

section Reach

variable {κ : Type} {spec : OracleSpec κ} {Pq : κ → Prop}

/-- A pure result needs only the result predicate. -/
theorem reach_pure {α : Type} {Q : α → Prop} {a : α} (h : Q a) :
    Reach Pq Q (pure a : OracleComp spec α) := h

/-- An allowed query preserves the reachability condition when every answer has an allowed
continuation. -/
theorem reach_query_bind {α : Type} {Q : α → Prop} (t : κ) (k : spec.Range t → OracleComp spec α)
    (ht : Pq t) (hk : ∀ u, Reach Pq Q (k u)) :
    Reach Pq Q (liftM (OracleSpec.query t) >>= k) := ⟨ht, hk⟩

/-- Sequencing preserves the query condition if the continuation accepts every reachable result.
-/
theorem reach_bind {α β : Type} {Q : α → Prop} {Q' : β → Prop} :
    ∀ (oa : OracleComp spec α) (f : α → OracleComp spec β), Reach Pq Q oa →
      (∀ a, Q a → Reach Pq Q' (f a)) → Reach Pq Q' (oa >>= f)
  | .pure a, _, h, hf => hf a h
  | .liftBind _ k, f, h, hf => ⟨h.1, fun u => reach_bind (k u) f (h.2 u) hf⟩

/-- Weaker predicates on queries and results preserve reachability. -/
theorem reach_mono {α : Type} {Q Q' : α → Prop} {Pq' : κ → Prop} (hP : ∀ t, Pq t → Pq' t)
    (hQ : ∀ a, Q a → Q' a) : ∀ oa : OracleComp spec α, Reach Pq Q oa → Reach Pq' Q' oa
  | .pure a, h => hQ a h
  | .liftBind _ k, h => ⟨hP _ h.1, fun u => reach_mono hP hQ (k u) (h.2 u)⟩

/-- Mapping the result preserves the query condition and maps the result predicate. -/
theorem reach_map {α β : Type} {Q : α → Prop} {Q' : β → Prop} {oa : OracleComp spec α}
    (f : α → β) (h : Reach Pq Q oa) (hf : ∀ a, Q a → Q' (f a)) : Reach Pq Q' (f <$> oa) := by
  rw [map_eq_bind_pure_comp]
  exact reach_bind oa _ h fun a ha => reach_pure (hf a ha)

/-- A list traversal makes only queries that its element computations allow. -/
theorem reach_mapM {α β : Type} (f : α → OracleComp spec β)
    (hf : ∀ a, Reach Pq (fun _ => True) (f a)) :
    ∀ l : List α, Reach Pq (fun _ => True) (l.mapM f)
  | [] => trivial
  | a :: l => by
    rw [List.mapM_cons]
    exact reach_bind _ _ (hf a) fun _ _ => reach_bind _ _ (reach_mapM f hf l)
      fun _ _ => reach_pure trivial

/-- Concatenating the results of a traversal preserves the query condition of its steps. -/
theorem reach_flatMapM_loop {α β : Type} (f : α → OracleComp spec (List β))
    (hf : ∀ a, Reach Pq (fun _ => True) (f a)) :
    ∀ (l : List α) (bs : List (List β)),
      Reach Pq (fun _ => True) (List.flatMapM.loop f l bs)
  | [], _ => trivial
  | a :: l, bs => reach_bind _ _ (hf a) fun b _ => reach_flatMapM_loop f hf l (b :: bs)

end Reach

/-! ## The calls of a program of an operator -/

/-- A simulation of a computation whose calls have `Pout` makes only calls with `Pl`, when each
answer to a call with `Pout` does, from each state. -/
theorem reach_simulateQ_run {κ σ α : Type} {spec' : OracleSpec κ}
    {ι : Type} {hs : OracleSpec ι} {Pl : (unifSpec + hs).Domain → Prop} (Pout : κ → Prop)
    (impl : QueryImpl spec' (StateT σ (OracleComp (unifSpec + hs))))
    (himpl : ∀ t, Pout t → ∀ s, Reach Pl (fun _ => True) ((impl t).run s)) :
    ∀ (oa : OracleComp spec' α), Reach Pout (fun _ => True) oa →
      ∀ s, Reach Pl (fun _ => True) ((simulateQ impl oa).run s) := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro _ s
    simp only [simulateQ_pure, StateT.run_pure]
    exact reach_pure trivial
  | query_bind t k ih =>
    intro h s
    obtain ⟨ht, hk⟩ : Pout t ∧ ∀ u, Reach Pout (fun _ => True) (k u) := h
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_bind]
    exact reach_bind _ _ (himpl t ht s) fun p _ => ih p.1 (hk p.1) p.2

/-- A call of a program of an operator is a local call with `Pl`, or a round, or a call. -/
def PartyQuery (C : Committee) (E : Type) (Pl : (unifSpec + hs).Domain → Prop)
    (t : (PartySpec hs C E RealSpec).Domain) : Prop :=
  ∀ q, t = Sum.inl (Sum.inl q) → Pl q

section Party

variable {Pl : (unifSpec + hs).Domain → Prop}

private theorem reach_liftComp_bind {α β : Type} {Q : β → Prop} {Q' : α → Prop}
    (oa : OracleComp (unifSpec + hs) β) (f : β → OracleComp (PartySpec hs C E RealSpec) α)
    (h : Reach Pl Q oa) (hf : ∀ b, Q b → Reach (PartyQuery C E Pl) Q' (f b)) :
    Reach (PartyQuery C E Pl) Q' (liftComp oa (PartySpec hs C E RealSpec) >>= f) := by
  induction oa using OracleComp.inductionOn with
  | pure b => simpa using hf b h
  | query_bind t k ih =>
    simp only [liftComp_bind, liftComp_query, bind_assoc]
    have hq : ((OracleSpec.query t).cont <$> liftM (OracleSpec.query (OracleSpec.query t).input) :
        OracleComp (PartySpec hs C E RealSpec) _) =
        OracleComp.lift (OracleSpec.query (spec := PartySpec hs C E RealSpec)
          (Sum.inl (Sum.inl t))) := by
      rcases t with n | x <;> rfl
    rw [hq]
    exact ⟨fun q e => by cases e; exact h.1, fun u => ih u (h.2 u)⟩

/-- An allowed local step can continue from any result that satisfies its predicate. -/
theorem reach_localStep_bind {α β : Type} {Q : β → Prop} {Q' : Option α → Prop}
    (l : OracleComp (unifSpec + hs) β) (f : β → PartyM hs C E RealSpec α) (h : Reach Pl Q l)
    (hf : ∀ b, Q b → Reach (PartyQuery C E Pl) Q' (f b).run) :
    Reach (PartyQuery C E Pl) Q' (localStep l >>= f).run := by
  have e : (localStep (E := E) (G := RealSpec) l >>= f).run =
      liftComp l (PartySpec hs C E RealSpec) >>= fun b => (f b).run := by
    simp [localStep, OptionT.run_bind, OptionT.lift]
  rw [e]
  exact reach_liftComp_bind l _ h hf

/-- An exchange preserves the reachability condition if abort and every inbox meet its
obligations. -/
theorem reach_exchange_bind {α : Type} {Q : Option α → Prop} (outbox : Mail C E)
    (f : Mail C E → PartyM hs C E RealSpec α) (hnone : Q none)
    (hf : ∀ inbox, Reach (PartyQuery C E Pl) Q (f inbox).run) :
    Reach (PartyQuery C E Pl) Q (exchange outbox >>= f).run := by
  have e : (exchange (C := C) (G := RealSpec) outbox >>= f).run =
      OracleComp.lift (OracleSpec.query (spec := PartySpec hs C E RealSpec)
        (Sum.inl (Sum.inr outbox))) >>= fun inbox =>
          if C.parties.any fun j => Msg.isAbort (inbox j) then pure none else (f inbox).run := by
    simp only [exchange, OptionT.run_bind, OptionT.lift, bind_assoc, OptionT.run_mk, pure_bind,
      Option.elimM]
    refine bind_congr fun inbox => ?_
    simp only [Option.elim]
    split <;> simp_all
  rw [e]
  refine ⟨fun q e => (by change Sum.inl (Sum.inr outbox) = Sum.inl (Sum.inl q) at e; cases e),
    fun inbox => ?_⟩
  show Reach _ Q (if C.parties.any fun j => Msg.isAbort (inbox j) then pure none else (f inbox).run)
  split_ifs
  · exact hnone
  · exact hf inbox

/-- Sequential operator programs propagate abort and continue from each successful result. -/
theorem reach_optionT_bind {α β : Type} {Q : α → Prop} {Q' : Option β → Prop}
    (x : PartyM hs C E RealSpec α) (f : α → PartyM hs C E RealSpec β)
    (h : Reach (PartyQuery C E Pl) (fun o => ∀ a, o = some a → Q a) x.run) (hnone : Q' none)
    (hf : ∀ a, Q a → Reach (PartyQuery C E Pl) Q' (f a).run) :
    Reach (PartyQuery C E Pl) Q' (x >>= f).run := by
  rw [OptionT.run_bind]
  refine reach_bind _ _ h fun o ho => ?_
  rcases o with _ | a
  · exact hnone
  · exact hf a (ho a rfl)

/-- One round inherits its query and result conditions from its local steps and its abort case.
-/
theorem reach_oneRound {α ρ : Type} {Q : Option α → Prop} (l : OracleComp (unifSpec + hs) ρ)
    (out : ρ → Mail C E) (post : ρ → Mail C E → OracleComp (unifSpec + hs) (Option α))
    (hl : Reach Pl (fun _ => True) l) (hnone : Q none)
    (hpost : ∀ r inbox, Reach Pl Q (post r inbox)) :
    Reach (PartyQuery C E Pl) Q (oneRound l out post).run := by
  unfold oneRound
  refine reach_localStep_bind l _ hl fun r _ => reach_exchange_bind _ _ hnone fun inbox => ?_
  show Reach _ Q (liftComp (post r inbox) _)
  rw [← bind_pure (liftComp (post r inbox) _)]
  exact reach_liftComp_bind _ _ (hpost r inbox) fun b hb => reach_pure hb

/-- A program with two exchanges inherits its query and result conditions from its local steps
and its abort case. -/
theorem reach_twoRound {α ρ : Type} {Q : Option α → Prop} (l : OracleComp (unifSpec + hs) ρ)
    (out1 : ρ → Mail C E) (out2 : ρ × Mail C E → Mail C E)
    (post : ρ × Mail C E → Mail C E → OracleComp (unifSpec + hs) (Option α))
    (hl : Reach Pl (fun _ => True) l) (hnone : Q none)
    (hpost : ∀ m inbox, Reach Pl Q (post m inbox)) :
    Reach (PartyQuery C E Pl) Q (twoRound l out1 out2 post).run := by
  unfold twoRound
  refine reach_localStep_bind l _ hl fun r _ => reach_exchange_bind _ _ hnone fun inbox =>
    reach_exchange_bind _ _ hnone fun inbox2 => ?_
  show Reach _ Q (liftComp (post (r, inbox) inbox2) _)
  rw [← bind_pure (liftComp (post (r, inbox) inbox2) _)]
  exact reach_liftComp_bind _ _ (hpost _ _) fun b hb => reach_pure hb

/-- A local program inherits its query condition from its local step and its result condition
from its output. -/
theorem reach_zeroRound {α ρ : Type} {Q : Option α → Prop} (l : OracleComp (unifSpec + hs) ρ)
    (g : ρ → Option α) (hl : Reach Pl (fun _ => True) l) (hg : ∀ r, Q (g r)) :
    Reach (PartyQuery C E Pl) Q (zeroRound (C := C) (E := E) l g).run := by
  unfold zeroRound
  exact reach_localStep_bind l _ hl fun r _ => reach_pure (hg r)

/-- Each call of a program of an operator, after each answer, is a local call with `Pl`, or a
round. -/
def POk (Pl : (unifSpec + hs).Domain → Prop) {α : Type} (y : PartyM hs C E RealSpec α) : Prop :=
  Reach (PartyQuery C E Pl) (fun _ => True) y.run

/-- Returning a value makes no disallowed operator query. -/
theorem pOk_pure {α : Type} (v : α) :
    POk (E := E) Pl (pure v : PartyM hs C E RealSpec α) := reach_pure trivial

/-- A conditional abort makes no disallowed local query. -/
theorem pOk_require (c : Prop) :
    POk (E := E) Pl (require c : PartyM hs C E RealSpec Unit) := by
  unfold require
  split_ifs
  · exact reach_pure trivial
  · exact reach_pure trivial

/-- Sequencing operator programs preserves their common local query restriction. -/
theorem POk.bind {α β : Type} {x : PartyM hs C E RealSpec α}
    {f : α → PartyM hs C E RealSpec β} (hx : POk Pl x)
    (hf : ∀ a, POk Pl (f a)) : POk Pl (x >>= f) :=
  reach_optionT_bind (Q := fun _ => True) _ _
    (reach_mono (fun _ h => h) (fun _ _ _ _ => trivial) _ hx) trivial fun a _ => hf a

/-- Exchanging messages preserves the local query restriction of the continuation. -/
theorem pOk_exchange_bind {α : Type} (outbox : Mail C E)
    {f : Mail C E → PartyM hs C E RealSpec α} (hf : ∀ inbox, POk Pl (f inbox)) :
    POk Pl (exchange outbox >>= f) :=
  reach_exchange_bind _ _ trivial hf

/-- A network exchange makes no disallowed local query. -/
theorem pOk_exchange (outbox : Mail C E) :
    POk Pl (exchange outbox : PartyM hs C E RealSpec (Mail C E)) := by
  rw [← bind_pure (exchange outbox)]
  exact pOk_exchange_bind _ fun _ => pOk_pure _

/-- A local operator step inherits the query restriction of its computation. -/
theorem pOk_localStep {α : Type} {l : OracleComp (unifSpec + hs) α}
    (h : Reach Pl (fun _ => True) l) :
    POk Pl (localStep l : PartyM hs C E RealSpec α) := by
  rw [← bind_pure (localStep l)]
  exact reach_localStep_bind l _ h fun _ _ => reach_pure trivial

end Party

/-! ## The stream calls -/

/-- A call of the stream oracle at a label of `win`, or a call of another oracle. -/
def StreamIn (hs : OracleSpec ι) (win : ℕ → Prop) (t : (unifSpec + StreamWorld hs C).Domain) :
    Prop :=
  ∀ x, t = .inr (.inr x) → win x.2.1

private theorem streamIn_mono {win win' : ℕ → Prop} (h : ∀ ρ, win ρ → win' ρ)
    (t : (unifSpec + StreamWorld hs C).Domain) (ht : StreamIn hs win t) : StreamIn hs win' t :=
  fun x e => h _ (ht x e)

/-- A program that calls the stream oracle only in `win` keeps each cached stream input outside
`win`. -/
theorem partyKeeps_of_reach [∀ t, SampleableType (hs.Range t)] {win : ℕ → Prop} {β : Type}
    {Q : β → Prop} :
    ∀ x : OracleComp (PartySpec (StreamWorld hs C) C E RealSpec) β,
      Reach (PartyQuery C E (StreamIn hs win)) Q x → PartyKeeps win x
  | .pure _, _ => trivial
  | .liftBind (Sum.inl (Sum.inl q)) k, h =>
      ⟨queryKeeps_of win q (h.1 q rfl), fun u => partyKeeps_of_reach (k u) (h.2 u)⟩
  | .liftBind (Sum.inl (Sum.inr _)) k, h => fun u => partyKeeps_of_reach (k u) (h.2 u)
  | .liftBind (Sum.inr _) k, h => fun u => partyKeeps_of_reach (k u) (h.2 u)

/-- Lifting a base computation introduces no stream query outside the window. -/
theorem reach_liftStreams (win : ℕ → Prop) {β : Type} (oa : OracleComp (unifSpec + hs) β) :
    Reach (StreamIn hs win) (fun _ => True) (Dkg.liftStreams (C := C) oa) := by
  induction oa using OracleComp.inductionOn with
  | pure b => trivial
  | query_bind t k ih =>
    unfold Dkg.liftStreams at ih ⊢
    rw [simulateQ_bind, simulateQ_query]
    rcases t with n | x
    · exact reach_bind _ _ (reach_query_bind (Q := fun _ => True) _ _
        (fun y h => by cases h) fun _ => trivial) fun u _ => ih u
    · exact reach_bind _ _ (reach_query_bind (Q := fun _ => True) _ _
        (fun y h => by cases h) fun _ => trivial) fun u _ => ih u

/-! ## The local computations of the instructions -/

section Local

variable (real : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)

/-- The PRSS draws of round `ρ` call the stream oracle only at `ρ`. -/
private theorem reach_rerandDraws {win : ℕ → Prop} (ctx : Context C) {ρ : ℕ} (hρ : win ρ) (count : ℕ) :
    Reach (StreamIn hs win) (fun _ => True) (rerandDraws (E := E) (hiddenHash real D) ctx ρ count) := by
  have draw : ∀ name key, Reach (StreamIn hs win) (fun _ => True)
      ((bitCodec (E := E) (hiddenHash real D)).draw name key ρ 0 count) := by
    intro name key
    show Reach _ _ (prgBits (hiddenHash real D) name key ρ 0 count)
    unfold prgBits
    refine reach_bind _ _ (reach_mapM _ (fun position => ?_) _) fun _ _ => reach_pure trivial
    show Reach _ _ (if Hidden D name then _ else _)
    split_ifs
    · exact (reach_query_bind (spec := unifSpec + StreamWorld hs C) (Pq := StreamIn hs win)
        (Q := fun _ => True) (.inr (.inr ((name, key), ρ, 0, position))) pure
        (fun x e => (by cases e; exact hρ)) fun _ => trivial : _)
    · exact reach_liftStreams win _
  unfold rerandDraws
  refine reach_bind _ _ (reach_mapM _ (fun T => ?_) _) fun _ _ =>
    reach_bind _ _ (reach_mapM _ (fun j => ?_) _) fun _ _ => reach_pure trivial
  · split_ifs
    · exact draw _ _
    · exact reach_pure trivial
  · split_ifs
    · exact reach_pure trivial
    · exact draw _ _

/-- The PRF calls of `input` make no stream call. -/
private theorem reach_inputLocal (win : ℕ → Prop) (block : Block) (a : ExecState C P) :
    Reach (StreamIn hs win) (fun _ => True) (inputLocal (hiddenHash real D) block a) := by
  unfold inputLocal
  refine reach_mapM _ (fun T => ?_) _
  split_ifs
  · exact reach_flatMapM_loop _ (fun x => reach_map _ (reach_liftStreams win _) fun _ _ => trivial)
      _ []
  · exact reach_pure trivial

end Local

/-! ## Each instruction calls the stream oracle only at its labels -/

/-- The schedule after `input` on any results of its hash calls. -/
private theorem Scheduled.ofInputSet {s : Sym} {label : ℕ} {ctx : Context C} {a : ExecState C P}
    (block : Block) (select : P → ℕ) (r : List (List Bit))
    (h : Scheduled s label ctx a) (hst : s.stage = .idle ∨ s.stage = .inputs)
    (hl : s.layers = 0) (hc : block.circuit (select a.pub) = block.circuit 0) :
    Scheduled { s with stage := .inputs, blocks := s.blocks ++ [block] } label ctx
      (inputSet block select a r) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have w0 : s.pendingWidth = 0 := by rcases hst with e | e <;> simp [Sym.pendingWidth, e]
  have t0 : s.tupleCounts = [] := by rcases hst with e | e <;> simp [Sym.tupleCounts, e, hl]
  refine ⟨h1, ?_, ?_, h4, ?_, ?_, fun _ => h7 w0, h8, h9, h10⟩
  · simp [inputSet, h2, hc]
  · simp [inputSet, h3]
  · rw [show (inputSet block select a r).tuples = a.tuples from rfl, h5, t0]
    simp [Sym.tupleCounts, hl]
  · rw [show (inputSet block select a r).pending = a.pending from rfl, h6, w0]
    simp [Sym.pendingWidth]

private theorem symFrom_append' : ∀ (pre q : Program P) (s₀ : Sym),
    Program.symFrom s₀ (pre ++ q) = (Program.symFrom s₀ pre).bind fun s => Program.symFrom s q
  | [], q, s₀ => by simp [Program.symFrom]
  | i :: pre, q, s₀ => by
      simp only [List.cons_append, Program.symFrom]
      cases i.next s₀ with
      | none => rfl
      | some s₁ => exact symFrom_append' pre q s₁

/-- A label below the next label after a prefix of a proper run is in the window of the run. -/
theorem Run.window_of_prefix (R : Run C P) (proper : R.Proper) {q : Program P}
    (path : q <+: R.program) {ρ : ℕ} (lo : R.session * labelSpace ≤ ρ) (hi : ρ < R.label q) :
    R.window ρ := by
  obtain ⟨t, ht⟩ := path
  have total := proper.2.2.2
  have le := sumFrom_le_append (fun s i => i.labels s) q t Sym.start
  rw [ht] at le
  unfold Run.label at hi
  unfold Program.labels at total hi
  unfold Run.window
  rw [add_mul, one_mul]
  omega

/-! ## The round labels of `check` -/

/-- A step on the run state that calls the stream oracle only at the next `c` round labels, on each
answer, and that moves the label by `c` and keeps the tag. -/
private def LabelsS {α : Type} (c : ℕ) (m : RunM (StreamWorld hs C) C E RealSpec α) : Prop :=
  ∀ st : RunState C,
    Reach (PartyQuery C E (StreamIn hs fun ρ => st.label ≤ ρ ∧ ρ < st.label + c))
      (fun o => ∀ p, o = some p → p.2.label = st.label + c ∧ p.2.tag = st.tag) (m.run st).run

section Labels

private theorem LabelsS.seq {α β : Type} {a b : ℕ} {x : RunM (StreamWorld hs C) C E RealSpec α}
    {k : α → RunM (StreamWorld hs C) C E RealSpec β} (hx : LabelsS a x)
    (hk : ∀ v, LabelsS b (k v)) : LabelsS (a + b) (x >>= k) := by
  intro st
  rw [StateT.run_bind]
  refine reach_optionT_bind _ _ (reach_mono (fun t ht q e => streamIn_mono
    (fun ρ h => ⟨h.1, by omega⟩) q (ht q e)) (fun _ h => h) _ (hx st)) (fun _ e => by cases e)
    fun p hp => ?_
  obtain ⟨hl, ht⟩ := hp
  refine reach_mono (fun t ht q e => streamIn_mono (fun ρ h => ⟨by omega, by omega⟩) q (ht q e))
    (fun o h p' e => ?_) _ (hk p.1 p.2)
  obtain ⟨l, t⟩ := h p' e
  exact ⟨by omega, t.trans ht⟩

private theorem LabelsS.cast {α : Type} {n m : ℕ} {x : RunM (StreamWorld hs C) C E RealSpec α}
    (hx : LabelsS n x) (h : n = m) : LabelsS m x := h ▸ hx

private theorem labelsS_pure {α : Type} (v : α) :
    LabelsS 0 (pure v : RunM (StreamWorld hs C) C E RealSpec α) := fun st => by
  rw [StateT.run_pure]
  exact reach_pure fun p e => by
    cases e
    exact ⟨rfl, rfl⟩

private theorem labelsS_get : LabelsS 0 (get : RunM (StreamWorld hs C) C E RealSpec (RunState C)) :=
  fun st => by
    rw [StateT.run_get]
    exact reach_pure fun p e => by
      cases e
      exact ⟨rfl, rfl⟩

private theorem labelsS_modify (f : RunState C → RunState C)
    (hf : ∀ st, (f st).label = st.label ∧ (f st).tag = st.tag) :
    LabelsS 0 (modify f : RunM (StreamWorld hs C) C E RealSpec PUnit) := fun st => by
  simp only [modify, StateT.run_modifyGet]
  exact reach_pure fun p e => by
    cases e
    exact hf st

private theorem labelsS_lift {α : Type} {y : PartyM (StreamWorld hs C) C E RealSpec α} (hy : POk (StreamIn hs fun _ => False) y) :
    LabelsS 0 (StateT.lift y : RunM (StreamWorld hs C) C E RealSpec α) := fun st => by
  rw [StateT.run_lift]
  refine reach_optionT_bind (Q := fun _ => True) _ _ (reach_mono (fun t ht q e => streamIn_mono
    (fun ρ h => h.elim) q (ht q e)) (fun _ _ _ _ => trivial) _ hy) (fun _ e => by cases e)
    fun a _ => ?_
  exact reach_pure fun p e => by
    cases e
    exact ⟨rfl, rfl⟩

private theorem labelsS_foldlM {α β : Type} (f : α → β → RunM (StreamWorld hs C) C E RealSpec α) (r : ℕ)
    (h : ∀ acc b, LabelsS r (f acc b)) :
    ∀ (l : List β) (init : α), LabelsS (l.length * r) (l.foldlM f init)
  | [], init => by
    rw [List.foldlM_nil, List.length_nil, Nat.zero_mul]
    exact labelsS_pure init
  | b :: l, init => by
    rw [List.foldlM_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact (h init b).seq fun acc => labelsS_foldlM f r h l acc

variable (real : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C) [Field E] [Algebra Bit E]
  (K : Constants C E) (ctx : Context C)

/-- The bits of a stream of round `ρ` call the stream oracle only at `ρ`. -/
private theorem reach_prgBits (name : KeyName C) (key : Seed) (ρ idx count : ℕ) :
    Reach (StreamIn hs (· = ρ)) (fun _ => True) (prgBits (hiddenHash real D) name key ρ idx count) := by
  unfold prgBits
  refine reach_bind _ _ (reach_mapM _ (fun position => ?_) _) fun _ _ => reach_pure trivial
  show Reach _ _ (if Hidden D name then _ else _)
  split_ifs
  · exact (reach_query_bind (spec := unifSpec + StreamWorld hs C) (Pq := StreamIn hs (· = ρ))
      (Q := fun _ => True) (.inr (.inr ((name, key), ρ, idx, position))) pure
      (fun x e => (by cases e; rfl)) fun _ => trivial : _)
  · exact reach_liftStreams _ _

omit [Field E] [Algebra Bit E] in
private theorem labelsS_prssRandomness {R : Type} [Zero R] (codec : Codec (StreamWorld hs C) C E R)
    (idx count : ℕ)
    (hdraw : ∀ name key ρ, Reach (StreamIn hs (· = ρ)) (fun _ => True) (codec.draw name key ρ idx count)) :
    LabelsS 1 (prssRandomness (G := RealSpec) ctx codec idx count) := fun st => by
  have draw : ∀ name key, Reach (StreamIn hs fun ρ => st.label ≤ ρ ∧ ρ < st.label + 1)
      (fun _ => True) (codec.draw name key st.label idx count) := fun name key =>
    reach_mono (fun t ht => streamIn_mono (fun ρ h => by omega) t ht) (fun _ h => h) _
      (hdraw name key st.label)
  unfold prssRandomness freshLabel
  simp only [StateT.run_bind, StateT.run_modifyGet, StateT.run_lift, StateT.run_pure, pure_bind,
    bind_assoc]
  refine reach_localStep_bind _ _ (reach_mapM _ (fun T => ?_) _) fun _ _ =>
    reach_localStep_bind _ _ (reach_mapM _ (fun j => ?_) _) fun _ _ => reach_pure fun p e => ?_
  · split_ifs
    · exact draw _ _
    · exact reach_pure trivial
  · split_ifs
    · exact reach_pure trivial
    · exact draw _ _
  · cases e
    exact ⟨rfl, rfl⟩

private theorem reach_elementDraw (name : KeyName C) (key : Seed) (ρ idx count : ℕ) :
    Reach (StreamIn hs (· = ρ)) (fun _ => True)
      ((elementCodec (hiddenHash real D) K).draw name key ρ idx count) :=
  reach_bind _ _ (reach_prgBits real D name key ρ idx _) fun _ _ => reach_pure trivial

private theorem noStream_openSh (v : ℕ → E) (count : ℕ) :
    POk (StreamIn hs fun _ => False) (openSh (hs := StreamWorld hs C) (G := RealSpec) K ctx v count) := by
  unfold openSh
  dsimp only
  exact pOk_exchange_bind _ fun _ => (pOk_require _).bind fun _ => pOk_pure _

private theorem labelsS_coin (count : ℕ) :
    LabelsS 1 ((realCheckBuildingBlocks (G := RealSpec) (hiddenHash real D) K ctx).coin count) := by
  dsimp only [realCheckBuildingBlocks]
  refine (labelsS_prssRandomness ctx _ 1 count (fun name key ρ => reach_elementDraw real D K name key ρ _ _)).seq
    (fun r => ?_) |>.cast (Nat.add_zero 1)
  unfold coinWith
  exact ((labelsS_lift (noStream_openSh K ctx _ _)).seq fun _ => labelsS_pure _).cast rfl

private theorem labelsS_extendMult (products : List (Product C E)) :
    LabelsS 1 ((realCheckBuildingBlocks (G := RealSpec) (hiddenHash real D) K ctx).extendMult
      products) := by
  dsimp only [realCheckBuildingBlocks]
  refine ((labelsS_prssRandomness ctx _ 0 _ (fun name key ρ => reach_elementDraw real D K name key ρ _ _)).seq fun r => ?_).cast
    (Nat.add_zero 1)
  rcases r with ⟨r, Z⟩
  unfold reshare record
  exact ((labelsS_lift (pOk_exchange _)).seq fun _ =>
    (labelsS_modify _ (by intro; exact ⟨rfl, rfl⟩)).seq fun _ => labelsS_pure _).cast rfl

private theorem labelsS_randElements (count : ℕ) :
    LabelsS 1 ((realCheckBuildingBlocks (G := RealSpec) (hiddenHash real D) K ctx).randElements
      count) := by
  dsimp only [realCheckBuildingBlocks]
  exact labelsS_prssRandomness ctx _ 1 count (fun name key ρ => reach_elementDraw real D K name key ρ _ _)

private theorem labelsS_compareMult {d : ℕ} (r : Fin d → E) (products : List (Product C E)) :
    LabelsS 1 (compareMult (hiddenHash real D) K ctx r products) := by
  unfold compareMult
  refine (labelsS_get.seq fun _ => ((labelsS_prssRandomness ctx _ 0 _
    (fun name key ρ => reach_elementDraw real D K name key ρ _ _)).seq fun r => ?_)).cast
    (show 0 + (1 + 0) = 1 from rfl)
  rcases r with ⟨r, Z⟩
  unfold reshareExtra record
  exact ((((labelsS_lift (pOk_exchange _)).seq fun _ =>
    (labelsS_modify _ (by intro; exact ⟨rfl, rfl⟩)).seq fun _ => labelsS_pure _).seq fun _ =>
      (labelsS_lift (pOk_require _)).seq fun _ => labelsS_pure _)).cast rfl

private theorem labelsS_sliceReshare {d : ℕ} (r : Fin d → E) (j : ℕ) (products : List (Product C E)) :
    LabelsS 1 (if j = 0 then compareMult (hiddenHash real D) K ctx r products
      else (realCheckBuildingBlocks (hiddenHash real D) K ctx).extendMult products) := by
  split_ifs
  · exact labelsS_compareMult real D K ctx r products
  · exact labelsS_extendMult real D K ctx products

private theorem labelsS_checkViews (tuples : List (Tuple C)) (h : (tuples.map (·.count)).sum ≠ 0) :
    LabelsS (2 * halvings (tuples.map (·.count)).sum + 4)
      (checkViews (hiddenHash real D) K ctx (realCheckBuildingBlocks (hiddenHash real D) K ctx)
        tuples) := by
  have hs : sliceBits ≤ halvings (tuples.map (·.count)).sum := Nat.le_add_right _ _
  unfold checkViews
  dsimp only
  simp only [h, ↓reduceIte]
  rw [show 2 * halvings (tuples.map (·.count)).sum + 4 = 1 + (0 + ((List.range sliceBits).length * 2 +
      ((List.range (halvings (tuples.map (·.count)).sum - sliceBits)).length * 2 +
        (1 + (1 + (1 + (0 + (0 + 0)))))))) by simp only [List.length_range]; omega]
  apply (labelsS_coin real D K ctx _).seq
  intro τ
  apply (labelsS_lift (pOk_require _)).seq
  intro _
  refine (labelsS_foldlM _ 2 (fun acc j => ?_) _ _).seq ?_
  · obtain ⟨xs, ys, D'⟩ := acc
    exact (labelsS_sliceReshare real D K ctx _ j _).seq fun _ =>
      ((labelsS_coin real D K ctx _).seq fun _ => labelsS_pure _).cast rfl
  intro p
  apply (labelsS_foldlM _ 2 (fun acc j => (labelsS_extendMult real D K ctx _).seq fun _ =>
    ((labelsS_coin real D K ctx _).seq fun _ => labelsS_pure _).cast rfl) _ _).seq
  intro p'
  exact (labelsS_randElements real D K ctx _).seq fun _ =>
    (labelsS_extendMult real D K ctx _).seq fun _ =>
      (labelsS_coin real D K ctx _).seq fun _ =>
        (labelsS_lift (pOk_require _)).seq fun _ =>
          (labelsS_lift (noStream_openSh K ctx _ _)).seq fun _ =>
            labelsS_lift (pOk_require _)

end Labels

section Instrs

variable (real : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E] (K : Constants C E)
  (mode : ReshareMode)

/-- Instruction `i` of a proper run calls the stream oracle only at its own round labels, on each
answer, and each state after it has the next schedule. -/
private def InstrKeeps (i : Instr P) : Prop :=
  ∀ R : Run C P, R.Proper → ∀ (pre : Program P) (s s' : Sym),
    pre ++ [i] <+: R.program → pre.symFrom Sym.start = some s → i.next s = some s' →
    ∀ (em : Option (Emulation C)) (ctx : Context C) (a : ExecState C P),
      Scheduled s (R.label pre) ctx a →
      Reach (PartyQuery C E (StreamIn hs fun ρ => R.label pre ≤ ρ ∧ ρ < R.label (pre ++ [i])))
        (fun o => ∀ a', o = some a' → Scheduled s' (R.label (pre ++ [i])) ctx a')
        ((Program.exec (hiddenHash real R.D) K mode em [i]).runFrom a).run

private theorem inputKeeps (block : Block) (select : P → ℕ) :
    InstrKeeps real K mode (.input block select : Instr P) := by
  intro R proper pre s s' path hsym next em ctx a sched
  simp only [Instr.next] at next
  split_ifs at next with hst
  cases next
  have label : R.label (pre ++ [Instr.input block select]) = R.label pre := by
    simp [Run.label, Program.labels, sumFrom_append_single _ hsym, Instr.labels]
  have hl0 : s.layers = 0 := layers_of_symFrom pre Sym.start s hsym (fun _ => rfl) hst.1
  have hc : ∀ k, block.circuit k = block.circuit 0 :=
    circuit_of_static (static_of_mem (select := select) proper.1 (path.subset (by simp)))
  rw [exec_input, label]
  exact reach_zeroRound _ _ (reach_inputLocal real R.D _ block a) fun r a' e => by
    cases e
    exact sched.ofInputSet block select r hst.1 hl0 (hc _)

private theorem andKeeps : InstrKeeps real K mode (.and : Instr P) := by
  intro R _ pre s s' _ hsym next em ctx a sched
  simp only [Instr.next] at next
  split_ifs at next with hst
  cases next
  have hd' : a.layer < depth a.circuits ↔ s.layers < depth s.circuits := by
    rw [sched.2.2.2.1, sched.circuits]
  by_cases hd : s.layers < depth s.circuits
  · rw [R.label_and_lt hsym hd]
    have hwin : R.label pre ≤ a.run.label ∧ a.run.label < R.label pre + 1 := by
      rw [sched.2.2.2.2.2.2.2.1]
      omega
    cases mode
    · rw [exec_and_peer _ K em a (hd'.2 hd)]
      exact reach_oneRound _ _ _ (reach_rerandDraws real R.D a.ctx hwin _) (fun _ e => by cases e)
        fun rz inbox => reach_pure fun a' e => by
          cases e
          exact Scheduled.and (hiddenHash real R.D) K sched hst hd .peer _
    · rw [exec_and_collector _ K em a (hd'.2 hd)]
      exact reach_twoRound _ _ _ _ (reach_rerandDraws real R.D a.ctx hwin _) (fun _ e => by cases e)
        fun m inbox2 => reach_pure fun a' e => by
          cases e
          exact Scheduled.and (hiddenHash real R.D) K sched hst hd .collector _
  · have zero : (if s.layers < depth s.circuits then 1 else 0) = 0 := by simp [hd]
    rw [R.label_and hsym, zero, add_zero, exec_and_skip _ K mode em a (fun h => hd (hd'.1 h))]
    exact reach_pure fun a' e => by
      cases e
      exact sched.skip hst hd

private theorem outKeeps : InstrKeeps real K mode (.out : Instr P) := by
  intro R _ pre s s' _ hsym next em ctx a sched
  simp only [Instr.next] at next
  split_ifs at next with hst
  cases next
  have label : R.label (pre ++ [Instr.out]) = R.label pre := by
    simp [Run.label, Program.labels, sumFrom_append_single _ hsym, Instr.labels]
  rw [exec_out, label]
  exact reach_pure fun a' e => by
    cases e
    exact Scheduled.out K sched hst

private theorem rerandKeeps : InstrKeeps real K mode (.rerand : Instr P) := by
  intro R _ pre s s' _ hsym next em ctx a sched
  simp only [Instr.next] at next
  split_ifs at next with hst
  cases next
  rw [exec_rerand, R.label_rerand hsym]
  have hwin : R.label pre ≤ a.run.label ∧ a.run.label < R.label pre + 1 := by
    rw [sched.2.2.2.2.2.2.2.1]
    omega
  exact reach_oneRound _ _ _ (reach_rerandDraws real R.D a.ctx hwin _) (fun _ e => by cases e)
    fun rz inbox => reach_pure fun a' e => by
      cases e
      exact Scheduled.rerand (hiddenHash real R.D) K sched hst rz inbox

private theorem openKeeps (store : List (List Bit) → P → P) :
    InstrKeeps real K mode (.open store : Instr P) := by
  intro R _ pre s s' _ hsym next em ctx a sched
  simp only [Instr.next] at next
  split_ifs at next with hst
  cases next
  have label : R.label (pre ++ [Instr.open store]) = R.label pre := by
    simp [Run.label, Program.labels, sumFrom_append_single _ hsym, Instr.labels]
  rw [exec_open', label]
  refine reach_oneRound _ _ _ ?_ (fun _ e => by cases e) fun _ inbox => ?_
  · unfold openLoc
    rw [openDigests_hiddenHash]
    exact reach_liftStreams _ _
  · unfold openPost
    rw [openCheck_hiddenHash]
    refine reach_map _ (reach_liftStreams _ _) fun d _ a' e => ?_
    split_ifs at e
    cases e
    exact sched.open store _

private theorem publicKeeps [∀ t, SampleableType (hs.Range t)] (step : P → OracleComp PublicSpec (Option P)) :
    InstrKeeps real K mode (.public step : Instr P) := by
  intro R _ pre s s' _ hsym next em ctx a sched
  simp only [Instr.next] at next
  split_ifs at next with hst
  cases next
  have label : R.label (pre ++ [Instr.public step]) = R.label pre := by
    simp [Run.label, Program.labels, sumFrom_append_single _ hsym, Instr.labels]
  rw [exec_public, label, publicImpl_hiddenHash]
  exact reach_zeroRound _ _ (reach_liftStreams _ _) fun r a' e => by
    cases r with
    | none => cases e
    | some pub =>
      cases e
      exact sched

private theorem checkKeeps : InstrKeeps real K mode (.check : Instr P) := by
  intro R proper pre s s' isPrefix hsym next em ctx a sched
  have static : ∀ b ∈ s.blocks, b.static = true := by
    obtain ⟨t, ht⟩ := isPrefix
    have hp := proper.1
    rw [← ht] at hp
    simp only [Program.static, List.all_append, Bool.and_eq_true] at hp
    exact blocks_static pre Sym.start s (by simp [Sym.start]) hp.1.1 hsym
  simp only [Instr.next] at next
  split_ifs at next with stage
  cases next
  obtain ⟨wf, ne⟩ := symFrom_wellFormed pre Sym.start s (by simp [Sym.start])
    (by simp [Sym.start]) hsym
  have hcount : (a.tuples.map (·.count)).sum = s.tupleBits := by
    rw [sched.2.2.2.2.1]
    exact tupleCounts_sum s static stage
  have hpos : (a.tuples.map (·.count)).sum ≠ 0 := by
    rw [hcount]
    exact tupleBits_ne_zero s wf (ne (by rw [stage]; exact fun h => Stage.noConfusion h))
  have label : R.label (pre ++ [Instr.check]) =
      R.label pre + (2 * halvings (a.tuples.map (·.count)).sum + 4) := by
    rw [hcount]
    simp [Run.label, Program.labels, sumFrom_append_single _ hsym, Instr.labels, add_assoc]
  have h := labelsS_checkViews real R.D K a.ctx a.tuples hpos a.run
  rw [sched.2.2.2.2.2.2.2.1] at h
  rw [exec_check, label, OptionT.run_map]
  refine reach_map _ h fun o ho a' e => ?_
  rcases o with _ | p
  · cases e
  · cases e
    obtain ⟨hl, ht⟩ := ho p rfl
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, _, h9, h10⟩ := sched
    refine ⟨h1, h2, h3, h4, ?_, ?_, ?_, hl, ht.trans h9, h10⟩
    · rw [show ({ a with run := p.2 } : ExecState C P).tuples = a.tuples from rfl, h5]
      simp [Sym.tupleCounts, Sym.circuits, stage]
    · rw [show ({ a with run := p.2 } : ExecState C P).pending = a.pending from rfl, h6]
      simp [Sym.pendingWidth, Sym.circuits, stage]
    · intro hw
      apply h7
      simpa [Sym.pendingWidth, Sym.circuits, stage] using hw

/-- The program of a proper run calls the stream oracle only in the window of the run, from each
state with the schedule of its prefix, when each instruction calls it only at its labels. -/
private theorem Run.reach_of_keeps (instrs : ∀ i : Instr P, InstrKeeps real K mode i) (R : Run C P)
    (proper : R.Proper) (em : Option (Emulation C)) (ctx : Context C) :
    ∀ (p pre : Program P) (s : Sym) (a : ExecState C P), pre ++ p = R.program →
      pre.symFrom Sym.start = some s → Scheduled s (R.label pre) ctx a →
      Reach (PartyQuery C E (StreamIn hs R.window)) (fun _ => True)
        ((Program.exec (hiddenHash real R.D) K mode em p).runFrom a).run
  | [], _, _, a, _, _, _ => by
      simp only [Program.exec, ExecM.runFrom, StateT.run_pure, map_pure]
      exact reach_pure trivial
  | i :: p, pre, s, a, hp, hsym, sched => by
      have path : pre ++ [i] <+: R.program := ⟨p, by rw [← hp]; simp⟩
      obtain ⟨s', next⟩ : ∃ s', i.next s = some s' := by
        have h := proper.allowed
        rw [← hp, symFrom_append', hsym] at h
        cases hn : i.next s with
        | none => simp [Program.symFrom, hn] at h
        | some s' => exact ⟨s', rfl⟩
      have mono : ∀ ρ, R.label pre ≤ ρ ∧ ρ < R.label (pre ++ [i]) → R.window ρ := fun ρ h =>
        R.window_of_prefix proper path (le_trans (Nat.le_add_right _ _) h.1) h.2
      rw [runFrom_cons]
      refine reach_optionT_bind _ _ (reach_mono (fun t ht q e => streamIn_mono mono q (ht q e))
        (fun _ h => h) _ (instrs i R proper pre s s' path hsym next em ctx a sched)) trivial
        fun a' ha' => Run.reach_of_keeps instrs R proper em ctx p (pre ++ [i]) s' a'
          (by rw [← hp]; simp) (symFrom_append_single hsym next) ha'

/-- The program of each proper run keeps each cached stream input outside the window of its
session, when `check` calls the stream oracle only at its labels. -/
private theorem programsKeepWindow_of_check [∀ t, SampleableType (hs.Range t)]
    (check : InstrKeeps real K mode (.check : Instr P)) : ProgramsKeepWindow real K mode P := by
  have instrs : ∀ i : Instr P, InstrKeeps real K mode i := fun i => by
    cases i with
    | input block select => exact inputKeeps real K mode block select
    | and => exact andKeeps real K mode
    | out => exact outKeeps real K mode
    | rerand => exact rerandKeeps real K mode
    | check => exact check
    | «open» store => exact openKeeps real K mode store
    | «public» step => exact publicKeeps real K mode step
  intro R proper ctx
  exact ⟨partyKeeps_of_reach _ (R.reach_of_keeps real K mode instrs proper none ctx R.program []
      Sym.start _ rfl rfl (scheduled_start R ctx)),
    partyKeeps_of_reach _ (R.reach_of_keeps real K mode instrs proper (some ⟨R.D, R.shifts⟩) ctx
      R.program [] Sym.start _ rfl rfl (scheduled_start R ctx))⟩

/-- The program of each proper run keeps each cached stream input outside the window of its
session. -/
private theorem programsKeepWindow [∀ t, SampleableType (hs.Range t)] : ProgramsKeepWindow real K mode P :=
  programsKeepWindow_of_check real K mode (checkKeeps real K mode)

/-- Each proper run writes stream cells only in the window of its session, from the start cut of
any keys, real and emulated. -/
theorem runsStayInWindow [∀ t, SampleableType (hs.Range t)] : RunsStayInWindow real K mode P :=
  runsStayInWindow_of_programs (programsKeepWindow real K mode)

end Instrs

end ThresholdLeanXmss.Mpc
