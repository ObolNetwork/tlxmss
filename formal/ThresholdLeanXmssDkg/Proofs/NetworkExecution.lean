module

public import ThresholdLeanXmssDkg.Proofs.Sharing
public import VCVio.ProgramLogic.Relational.SimulateQ.UntilBad

/-!
# Network execution and the lazy byte oracle

Mapping local outputs preserves network delivery. Two oracle programs can exchange order when
their handlers commute on results and the final cache.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

noncomputable section

namespace ThresholdLeanXmss.Dkg

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {κ : Type} {G : OracleSpec κ}

/-! ## The local steps of a program -/

section Advance

/-- An operator that returns a value finishes with that output. -/
theorem advance_run_pure {α : Type} (a : α) :
    advance (pure a : PartyM hs C E G α).run = pure (.done (some a)) := rfl

/-- A local oracle computation runs before its continuation advances. -/
theorem advance_localStep_bind {α β : Type} (oa : OracleComp (unifSpec + hs) β)
    (f : β → PartyM hs C E G α) :
    advance (localStep oa >>= f).run = oa >>= fun b => advance (f b).run := by
  have : (localStep (E := E) (G := G) oa >>= f).run =
      liftComp oa (PartySpec hs C E G) >>= fun b => (f b).run := by
    simp [localStep, OptionT.run_bind, OptionT.lift]
  rw [this, advance_liftComp_bind]

/-- The continuation of `exchange`.
It aborts on an abort frame from any operator. -/
def exchangeResume {α : Type} (f : Mail C E → PartyM hs C E G α) (inbox : Mail C E) :
    OracleComp (PartySpec hs C E G) (Option α) :=
  if C.parties.any fun j => Msg.isAbort (inbox j) then pure none else (f inbox).run

/-- An exchange waits with its outbox until the network supplies the inbox. -/
theorem advance_exchange_bind {α : Type} (outbox : Mail C E) (f : Mail C E → PartyM hs C E G α) :
    advance (exchange outbox >>= f).run = pure (.wait outbox (exchangeResume f)) := by
  have : (exchange (C := C) (G := G) outbox >>= f).run =
      OracleComp.lift (OracleSpec.query (spec := PartySpec hs C E G) (Sum.inl (Sum.inr outbox))) >>=
        exchangeResume f := by
    simp only [exchange, OptionT.run_bind, OptionT.lift, bind_assoc, OptionT.run_mk, pure_bind,
      Option.elimM]
    refine bind_congr fun inbox => ?_
    simp only [Option.elim]
    unfold exchangeResume
    split <;> simp_all
  rw [this]
  rfl

/-- A failed requirement aborts the operator before its continuation runs. -/
theorem advance_require_bind {α : Type} (c : Prop) (f : Unit → PartyM hs C E G α) :
    advance (require c >>= f).run = if c then advance (f ()).run else pure (.done none) := by
  unfold require
  split_ifs
  · simp
  · simp; rfl

end Advance

/-! ## Aborts -/

section Abort

variable {α : Type}

/-- A waiting operator delivers its outbox. -/
@[simp] theorem delivered_wait (outbox : Mail C E) (resume : Mail C E → OracleComp
    (PartySpec hs C E G) (Option α)) :
    (Step.wait outbox resume).delivered = outbox := rfl

/-- An operator that aborts sends an abort frame to every operator. -/
@[simp] theorem delivered_done_none : (Step.done (hs := hs) (C := C) (E := E) (G := G)
    (none : Option α)).delivered =
    fun _ => some .abort := rfl

/-- The inbox of operator `j` in a round, as `stepRound` builds it. -/
def roundInbox (D : Coalition C) (sent : C.Party → C.Party → Option (Msg E))
    (steps : C.Party → Step hs C E G α) (j : C.Party) : Mail C E :=
  fun k => if k ∈ D.1 then sent k j else (steps k).delivered j

end Abort

/-! ## Sequences and the world -/

section World

/-- Applying a pure function to each local result commutes with collecting the indexed
computations. -/
theorem sequenceFin_bind_pure {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} :
    ∀ {n : ℕ} (X : Fin n → m α) (h : Fin n → α → β),
    OverPermutation.sequenceFin (fun i => X i >>= fun r => pure (h i r)) =
      OverPermutation.sequenceFin X >>= fun rs => pure fun i => h i (rs i)
  | 0, X, h => by
    simp only [OverPermutation.sequenceFin, pure_bind]
    congr 1; funext i; exact i.elim0
  | n + 1, X, h => by
    simp only [OverPermutation.sequenceFin, bind_assoc, pure_bind]
    rw [sequenceFin_bind_pure (fun i : Fin n => X i.succ) (fun i => h i.succ)]
    simp only [bind_assoc, pure_bind]
    refine bind_congr fun a => bind_congr fun rs => ?_
    congr 1; funext i; cases i using Fin.cases <;> rfl

/-- Collecting fixed values gives the same indexed family without making a query. -/
theorem sequenceFin_pure {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type} :
    ∀ {n : ℕ} (f : Fin n → α), OverPermutation.sequenceFin (fun i => (pure (f i) : m α)) = pure f
  | 0, f => by
    simp only [OverPermutation.sequenceFin]; congr 1; funext i; exact i.elim0
  | n + 1, f => by
    simp only [OverPermutation.sequenceFin, pure_bind]
    rw [sequenceFin_pure (fun i : Fin n => f i.succ)]
    simp only [pure_bind]
    congr 1; funext i; cases i using Fin.cases <;> rfl

/-- Each component of a reachable joint output is reachable in its local computation. -/
theorem mem_support_sequenceFin_oc {ι : Type} {spec : OracleSpec ι} {α : Type} :
    ∀ {n : ℕ} (f : Fin n → OracleComp spec α) (x : Fin n → α), x ∈ support
        (OverPermutation.sequenceFin f) →
      ∀ i, x i ∈ support (f i)
  | 0, f, x, _ => fun i => i.elim0
  | n + 1, f, x, hx => by
    simp only [OverPermutation.sequenceFin, support_bind, Set.mem_iUnion, support_pure,
      Set.mem_singleton_iff] at hx
    obtain ⟨a, ha, t, ht, rfl⟩ := hx
    intro i
    cases i using Fin.cases with
    | zero => exact ha
    | succ i => exact mem_support_sequenceFin_oc (fun i : Fin n => f i.succ) t ht i

end World

/-! ## The map of the outputs of an execution -/

section Map

variable {α β : Type}

/-- A step with the output under `f`. -/
def Step.map (f : α → β) : Step hs C E G α → Step hs C E G β
  | .done out => .done (out.map f)
  | .wait outbox resume => .wait outbox fun inbox => Option.map f <$> resume inbox
  | .call input resume => .call input fun r => Option.map f <$> resume r

/-- Mapping a program's result commutes with advancing to its next network step. -/
theorem advance_map (f : α → β) (oa : OracleComp (PartySpec hs C E G) (Option α)) :
    advance (Option.map f <$> oa) = Step.map f <$> advance oa := by
  induction oa using OracleComp.inductionOn with
  | pure x => rfl
  | query_bind t k ih =>
    rcases t with (t | outbox) | input
    · have h : ∀ {γ : Type} (g : (unifSpec + hs).Range t → OracleComp (PartySpec hs C E G)
          (Option γ)),
          advance (liftM (OracleSpec.query (spec := PartySpec hs C E G) (Sum.inl (Sum.inl t))) >>=
            g) =
            OracleComp.lift (OracleSpec.query (spec := unifSpec + hs) t) >>= fun r => advance
                (g r) :=
        fun g => rfl
      rw [map_bind, h, h, map_bind]
      simp only [ih]
    · rw [map_bind]
      rfl
    · rw [map_bind]
      rfl

/-- Mapping the output of a step preserves its outbox. -/
theorem Step.outbox_map (f : α → β) (s : Step hs C E G α) : (Step.map f s).outbox = s.outbox := by
  cases s <;> rfl

/-- Mapping the output of a step preserves its delivered messages. -/
theorem Step.delivered_map (f : α → β) (s : Step hs C E G α) :
    (Step.map f s).delivered = s.delivered := by
  rcases s with (_ | _) | _ | _ <;> rfl

/-- Mapping the output of a step preserves and reflects termination. -/
theorem Step.isDone_map (f : α → β) (s : Step hs C E G α) : (Step.map f s).isDone = s.isDone := by
  cases s <;> rfl

/-- Reading the result of a mapped step maps its available output. -/
theorem Step.output_map (f : α → β) (s : Step hs C E G α) :
    (Step.map f s).output = s.output.map f := by
  cases s <;> rfl

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- Mapping local outputs before execution maps each operator's initial step. -/
theorem startSteps_map (Ro : Roles hs m) (hRo : ∀ {γ δ : Type} (g : γ → δ)
      (oa : OracleComp (unifSpec + hs) γ), Ro.honest (g <$> oa) = g <$> Ro.honest oa)
    (D : Coalition C) (f : α → β) (program : C.Party → PartyM hs C E G α) :
    startSteps Ro D (fun i => f <$> program i) =
      (fun steps i => Step.map f (steps i)) <$> startSteps Ro D program := by
  unfold startSteps
  have h : ∀ i : C.Party, (if i ∈ D.1 then pure (Step.done none) else
      Ro.honest (advance (f <$> program i).run)) =
      ((if i ∈ D.1 then pure (Step.done none) else Ro.honest (advance (program i).run)) >>=
        fun s => pure (Step.map f s)) := by
    intro i
    split_ifs
    · simp [Step.map]
    · rw [OptionT.run_map, advance_map, hRo, map_eq_bind_pure_comp]
      rfl
  simp only [h]
  rw [sequenceFin_bind_pure, map_eq_bind_pure_comp]
  rfl

private theorem sequenceFin_map_bind {γ δ ε : Type} {n : ℕ} (X : Fin n → m γ) (g : γ → δ)
    (k : (Fin n → δ) → m ε) :
    (OverPermutation.sequenceFin X >>= fun rs => k fun i => g (rs i)) =
      OverPermutation.sequenceFin (fun j => g <$> X j) >>= k := by
  have h' : (fun j => g <$> X j) = fun j => X j >>= fun r => pure (g r) := by
    funext j
    rw [map_eq_bind_pure_comp]
    rfl
  rw [h', sequenceFin_bind_pure, bind_assoc]
  simp only [pure_bind]

/-- Mapping operator outputs commutes with one round of network execution. -/
theorem stepRound_map (Ro : Roles hs m) (hRo : ∀ {γ δ : Type} (g : γ → δ)
      (oa : OracleComp (unifSpec + hs) γ), Ro.honest (g <$> oa) = g <$> Ro.honest oa)
    (D : Coalition C) (A : NetAdversary hs C E) (f : α → β) (state : A.State)
    (steps : C.Party → Step hs C E G α) :
    stepRound Ro D A state (fun i => Step.map f (steps i)) =
      (fun r => (r.1, (fun i => Step.map f (r.2.1 i)), r.2.2)) <$> stepRound Ro D A state steps :=
          by
  unfold stepRound
  simp only [Step.outbox_map, Step.delivered_map]
  simp only [map_bind, map_pure]
  refine bind_congr fun r => ?_
  rw [sequenceFin_map_bind (g := Step.map f) (k := fun steps' => pure (r.1, steps', r.2))]
  congr 2
  funext j
  cases hs : steps j with
  | done out => simp [Step.map]
  | wait outbox resume =>
    simp only [Step.map]
    split_ifs
    · simp [Step.map]
    · rw [advance_map, hRo]
  | call input resume => simp [Step.map]

/-- Mapping operator outputs commutes with running the network for its round budget. -/
theorem executeRounds_map (Ro : Roles hs m) (hRo : ∀ {γ δ : Type} (g : γ → δ)
      (oa : OracleComp (unifSpec + hs) γ), Ro.honest (g <$> oa) = g <$> Ro.honest oa)
    (D : Coalition C) (A : NetAdversary hs C E) (f : α → β) :
    ∀ (fuel : ℕ) (state : A.State) (steps : C.Party → Step hs C E G α),
    executeRounds Ro D A fuel state (fun i => Step.map f (steps i)) =
      (fun r => (r.1, fun i => (r.2 i).map f)) <$> executeRounds Ro D A fuel state steps
  | 0, state, steps => by simp [executeRounds, Step.output_map]
  | fuel + 1, state, steps => by
    simp only [executeRounds, Step.isDone_map]
    split_ifs
    · simp [Step.output_map]
    · rw [stepRound_map Ro hRo, map_bind, bind_map_left]
      refine bind_congr fun r => ?_
      exact executeRounds_map Ro hRo D A f fuel r.1 r.2.1

end Map

/-!
## Commuting computations on the lazy oracle
-/

section Cache

variable {σ : Type}

local notation "CacheM" => StateT σ ProbComp

/-- Two computations commute when, from every cache, the two orders give the same distribution of
the pair of results and the final cache. -/
def Commutes {α β : Type} (x : CacheM α) (y : CacheM β) : Prop :=
  ∀ s, (do let a ← x; let b ← y; pure (a, b)).run s =ᵈ (do let b ← y; let a ← x; pure (a, b)).run s

private theorem evalDist_run_bind_congr {α β : Type} (m : CacheM α) {f g : α → CacheM β}
    (h : ∀ a s, (f a).run s =ᵈ (g a).run s) (s : σ) :
    (m >>= f).run s =ᵈ (m >>= g).run s := by
  simp only [StateT.run_bind]
  exact EvalDistEq.bind_right _ fun p => h p.1 p.2

private theorem evalDist_run_bind_of_eq {α β : Type} {m₁ m₂ : CacheM α} (f : α → CacheM β)
    (s : σ) (h : m₁.run s =ᵈ m₂.run s) :
    (m₁ >>= f).run s =ᵈ (m₂ >>= f).run s := by
  rw [StateT.run_bind, StateT.run_bind]
  exact h.bind_left _

/-- Commuting computations give the same law in either order before a common continuation. -/
theorem Commutes.bind {α β γ : Type} {x : CacheM α} {y : CacheM β} (h : Commutes x y)
    (k : α → β → CacheM γ) (s : σ) :
    (do let a ← x; let b ← y; k a b).run s =ᵈ (do let b ← y; let a ← x; k a b).run s := by
  have e1 : (do let a ← x; let b ← y; k a b) =
      ((do let a ← x; let b ← y; pure (a, b)) >>= fun p => k p.1 p.2) := by simp [bind_assoc]
  have e2 : (do let b ← y; let a ← x; k a b) =
      ((do let b ← y; let a ← x; pure (a, b)) >>= fun p => k p.1 p.2) := by simp [bind_assoc]
  rw [e1, e2]
  exact evalDist_run_bind_of_eq _ s (h s)

/-- Commutation of two computations is symmetric. -/
theorem Commutes.symm {α β : Type} {x : CacheM α} {y : CacheM β} (h : Commutes x y) :
    Commutes y x := fun s => (h.bind (fun a b => pure (b, a)) s).symm

private theorem Commutes.map_left {α α' β : Type} {x : CacheM α} {y : CacheM β} (h : Commutes x y)
    (f : α → α') : Commutes (f <$> x) y := fun s => by
  have e1 : (do let a ← f <$> x; let b ← y; pure (a, b)) =
      (do let a ← x; let b ← y; pure (f a, b)) := by
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp]
  have e2 : (do let b ← y; let a ← f <$> x; pure (a, b)) =
      (do let b ← y; let a ← x; pure (f a, b)) := by
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp]
  rw [e1, e2]
  exact h.bind (fun a b => pure (f a, b)) s

private theorem Commutes.map_right {α β β' : Type} {x : CacheM α} {y : CacheM β} (h : Commutes x y)
    (f : β → β') : Commutes x (f <$> y) := (h.symm.map_left f).symm

private theorem commutes_pure {α β : Type} (x : CacheM α) (b : β) : Commutes x (pure b) := fun s => by
  have e : (do let b' ← (pure b : CacheM β); let a ← x; pure (a, b')) =
      (do let a ← x; let b' ← (pure b : CacheM β); pure (a, b')) := by
    rw [pure_bind]
    exact (bind_congr fun a => (pure_bind b fun b' => (pure (a, b') : CacheM (α × β)))).symm
  rw [e]

private theorem Commutes.bind_right {α β γ : Type} {x : CacheM α} {y : CacheM β} {g : β → CacheM γ}
    (h : Commutes x y) (hg : ∀ b, Commutes x (g b)) : Commutes x (y >>= g) := fun s => by
  have e1 : (do let a ← x; let c ← y >>= g; pure (a, c)) =
      (do let a ← x; let b ← y; (g b >>= fun c => pure (a, c))) := by simp only [bind_assoc]
  have e2 : (do let c ← y >>= g; let a ← x; pure (a, c)) =
      (do let b ← y; (do let c ← g b; let a ← x; pure (a, c))) := by simp only [bind_assoc]
  rw [e1, e2]
  exact (h.bind (fun a b => g b >>= fun c => pure (a, c)) s).trans
    (evalDist_run_bind_congr y (fun b s' => hg b s') s)

private theorem Commutes.bind_left {α β γ : Type} {x : CacheM α} {f : α → CacheM β} {y : CacheM γ}
    (h : Commutes x y) (hf : ∀ a, Commutes (f a) y) : Commutes (x >>= f) y :=
  (h.symm.bind_right fun a => (hf a).symm).symm

/-- If every pair of query handlers commutes, the oracle programs they interpret also commute.
-/
theorem commutes_simulateQ {κ : Type} {spec : OracleSpec κ} (I : QueryImpl spec CacheM)
    (hI : ∀ t t', Commutes (I t) (I t')) {α β : Type} (oa : OracleComp spec α)
    (ob : OracleComp spec β) : Commutes (simulateQ I oa) (simulateQ I ob) := by
  have hquery : ∀ t {β : Type} (ob : OracleComp spec β), Commutes (I t) (simulateQ I ob) := by
    intro t β ob
    induction ob using OracleComp.inductionOn with
    | pure b => rw [simulateQ_pure]; exact commutes_pure (I t) b
    | query_bind t' k ih =>
        rw [simulateQ_bind, simulateQ_query]
        exact ((hI t t').map_right _).bind_right ih
  induction oa using OracleComp.inductionOn with
  | pure a => rw [simulateQ_pure]; exact (commutes_pure (simulateQ I ob) a).symm
  | query_bind t k ih =>
      rw [simulateQ_bind, simulateQ_query]
      exact ((hquery t ob).map_left _).bind_left ih

section RandomOracle

variable {Dom : Type} {spec : OracleSpec Dom} [DecidableEq Dom] [∀ t, SampleableType (spec.Range t)]

private theorem run_liftM_stateT {α : Type} (p : ProbComp α) (s : σ) :
    (liftM p : StateT σ ProbComp α).run s = p >>= fun a => pure (a, s) := rfl

/-- Two lazy random oracle calls commute from every starting cache. -/
theorem commutes_randomOracle_randomOracle (x y : Dom) :
    Commutes (spec.randomOracle x) (spec.randomOracle y) := fun s => by
  simp only [randomOracle.apply_eq, StateT.run_bind, StateT.run_pure, bind_assoc,
    pure_bind, StateT.run_get]
  by_cases hxy : x = y
  · subst hxy
    rcases hs : s x with _ | u
    · simp only [StateT.run_bind, StateT.run_modifyGet, bind_assoc, pure_bind,
        QueryCache.cacheQuery_self, StateT.run_pure, EvalDistEq.refl]
    · simp only [StateT.run_pure, pure_bind, hs, EvalDistEq.refl]
  · rcases hs : s x with _ | u <;> rcases ht : s y with _ | v <;>
      simp only [StateT.run_bind, StateT.run_modifyGet, bind_assoc, pure_bind, StateT.run_pure,
        run_liftM_stateT, QueryCache.cacheQuery_of_ne _ _ hxy,
        QueryCache.cacheQuery_of_ne _ _ (Ne.symm hxy), hs, ht, EvalDistEq.refl]
    refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
    simp only [QueryCache.cacheQuery_comm s hxy, EvalDistEq.refl]

end RandomOracle

end Cache





/-! ## Shared facts -/

section Shared

/-- Every term has at least one operator that holds it. -/
theorem exists_holder (T : C.Term) : ∃ i, i ∈ C.holders T := by
  have hcard : (C.holders T).card = C.t := by
    have h1 := Finset.card_compl T.1
    simp only [Fintype.card_fin, T.2] at h1
    simp only [Committee.holders, h1, Committee.n]
    have := C.one_le_t
    omega
  have : (C.holders T).Nonempty := by
    rw [← Finset.card_pos, hcard]
    exact C.one_le_t
  exact this

end Shared

end ThresholdLeanXmss.Dkg
