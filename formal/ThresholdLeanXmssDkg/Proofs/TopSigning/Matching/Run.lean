module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Matching.Matching
public import ThresholdLeanXmssDkg.Proofs.TopSigning.Simulation.Honest

/-!
# The run invariant of the named flag bodies

A world with a log logs only the input of a charged byte call or an extra input (`LogsCharged`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Mpc

open OracleComp OracleSpec

/-- A relation between the first two states of a computation with two states over a log and the
state of an outer handler holds after the run when each step of the inner handler keeps it. -/
private theorem simulateQ_run_layers_inv₃ {ι κ : Type} {spec : OracleSpec.{0, 0} ι}
    {spec₁ : OracleSpec.{0, 0} κ} {F S W τ : Type} [EmptyCollection W] [Append W] [LawfulAppend W]
    (outer : QueryImpl spec₁ (StateT τ ProbComp))
    (inner : QueryImpl spec (StateT F (StateT S (WriterT W (OracleComp spec₁)))))
    (Inv : F → S → τ → Prop)
    (hstep : ∀ t f s q, Inv f s q →
      ∀ z ∈ support ((simulateQ outer (((inner t).run f).run s).run).run q),
        Inv z.1.1.1.2 z.1.1.2 z.2)
    {α : Type} (oa : OracleComp spec α) (f : F) (s : S) (q : τ) (h : Inv f s q)
    {z : (((α × F) × S) × W) × τ}
    (hz : z ∈ support ((simulateQ outer (((simulateQ inner oa).run f).run s).run).run q)) :
    Inv z.1.1.1.2 z.1.1.2 z.2 := by
  induction oa using OracleComp.inductionOn generalizing f s q z with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure, WriterT.run_pure', support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    exact h
  | query_bind t k ih =>
    rw [simulateQ_query_bind, StateT.run_bind, StateT.run_bind, WriterT.run_bind', simulateQ_bind,
      StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    rw [simulateQ_map, StateT.run_map, support_map] at hz
    obtain ⟨z', hz', rfl⟩ := hz
    exact ih _ y.1.1.1.2 y.1.1.2 y.2 (hstep t f s q h y hy) (z := z') hz'

end ThresholdLeanXmss.Mpc

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} (D : Coalition C) (w : SeedPriv C) {σ : Type}
  (outer : QueryImpl (DeriveOverSpec (TopX C D)) (StateT σ ProbComp)) (log : σ → List HashInput)
  (Extra : HashInput → Prop)

/-- **A log of charged calls** records only a charged byte input or an input allowed by the
extra set. -/
def LogsCharged : Prop :=
  ∀ t s, ∀ z ∈ support ((outer t).run s), ∀ e ∈ log z.2,
    e ∈ log s ∨ (t = .inr (.inl e) ∧ e ∈ topDset D w) ∨ Extra e

/-- Each input of a log `l` is in the start log `log₀`, a listed hash call of the forger, or an
extra input. -/
def ListedOrExtra (log₀ : List HashInput) (calls : List (unifSpec + HashSpec).Domain)
    (l : List HashInput) : Prop :=
  ∀ e ∈ l, e ∈ log₀ ∨ Sum.inr e ∈ calls ∨ Extra e

variable {D w outer log Extra}

/-- A computation with no charged call adds only extra inputs to the log. -/
private theorem log_of_isQueryBoundP_zero (houter : LogsCharged D w outer log Extra) {α : Type}
    (oa : OracleComp (DeriveOverSpec (TopX C D)) α) (hq : IsQueryBoundP oa (ChargedOver D w) 0)
    (s : σ) : ∀ z ∈ support ((simulateQ outer oa).run s), ∀ e ∈ log z.2, e ∈ log s ∨ Extra e := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    intro z hz e he
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Or.inl he
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hq
    have hpt : ¬ ChargedOver D w t := hq.1.resolve_right (lt_irrefl 0)
    intro z hz e he
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_bind, support_bind, Set.mem_iUnion, exists_prop] at hz
    obtain ⟨y, hy, hz⟩ := hz
    rcases ih y.1 (by simpa [hpt] using hq.2 y.1) y.2 z hz e he with h | h
    · rcases houter t s y hy e h with h' | ⟨rfl, h'⟩ | h'
      · exact Or.inl h'
      · exact (hpt h').elim
      · exact Or.inr h'
    · exact Or.inr h

/-- A hash call of the forger logs only its own input or an extra input. -/
private theorem forgerOver_logged (houter : LogsCharged D w outer log Extra)
    (t : (unifSpec + HashSpec).Domain) (s : σ) :
    ∀ z ∈ support ((simulateQ outer (forgerOver (X := TopX C D) t)).run s), ∀ e ∈ log z.2,
      e ∈ log s ∨ t = Sum.inr e ∨ Extra e := by
  intro z hz e he
  rcases t with n | b
  · have h : simulateQ outer (forgerOver (X := TopX C D) (.inl n)) = outer (.inl n) := by
      simp [forgerOver]
    rw [h] at hz
    rcases houter (.inl n) s z hz e he with h | ⟨h, -⟩ | h
    · exact Or.inl h
    · cases h
    · exact Or.inr (Or.inr h)
  · have h : simulateQ outer (forgerOver (X := TopX C D) (.inr b)) = outer (.inr (.inl b)) := by
      simp [forgerOver]
    rw [h] at hz
    rcases houter (.inr (.inl b)) s z hz e he with h | ⟨h, -⟩ | h
    · exact Or.inl h
    · cases h
      exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr h)

/-- The listed form of a log grows with the start log and the list. -/
private theorem listedOrExtra_of_le {log₀ : List HashInput} {calls calls' : List (unifSpec + HashSpec).Domain}
    {l l' : List HashInput} (h : ListedOrExtra Extra log₀ calls l) (hcalls : calls ⊆ calls')
    (hl : ∀ e ∈ l', e ∈ l ∨ Sum.inr e ∈ calls' ∨ Extra e) : ListedOrExtra Extra log₀ calls' l' :=
  fun e he => by
    rcases hl e he with h' | h' | h'
    · rcases h e h' with h'' | h'' | h''
      · exact Or.inl h''
      · exact Or.inr (Or.inl (hcalls h''))
      · exact Or.inr (Or.inr h'')
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr h')

/-- A step of `callImplOver` with `forgerOver` keeps the listed form of the log, when the
operators and the top sessions make no charged call and keep an invariant of their state. -/
private theorem callImplOver_listed (houter : LogsCharged D w outer log Extra)
    (hash : Tsig.Hash C (OracleComp (DeriveOverSpec (TopX C D))))
    (answer : Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (DeriveOverSpec (TopX C D)) ((TopSessionSpec C request × Bool) × Tsig.SignerState C))
    (Inv : Tsig.SignerState C → Prop)
    (hoperators : ∀ request st, Inv st →
      IsQueryBoundP ((staticOperators hash request).run st).run (ChargedOver D w) 0 ∧
      ∀ z ∈ support ((staticOperators hash request).run st).run, Inv z.1.2)
    (hanswer : ∀ st, Inv st → ∀ request,
      IsQueryBoundP (answer st request) (ChargedOver D w) 0 ∧ ∀ z ∈ support (answer st request), Inv z.2)
    (log₀ : List HashInput)
    (t : ((unifSpec + HashSpec) + (Tsig.OperatorSpec C + TopSessionSpec C)).Domain)
    (f : List (unifSpec + HashSpec).Domain × Bool) (st : Tsig.SignerState C) (q : σ)
    (h : Inv st ∧ ListedOrExtra Extra log₀ f.1 (log q)) :
    ∀ z ∈ support ((simulateQ outer (((callImplOver hash forgerOver answer t).run f).run st).run).run q),
      Inv z.1.1.2 ∧ ListedOrExtra Extra log₀ z.1.1.1.2.1 (log z.2) := by
  intro z hz
  rcases t with t | request | request
  · have e : (((callImplOver hash forgerOver answer (.inl t)).run f).run st).run =
        (fun a => (((a, (t :: f.1, f.2)), st), ∅)) <$> forgerOver t := by
      simp [callImplOver, StateT.run_monadLift]
    rw [e, simulateQ_map, StateT.run_map, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    refine ⟨h.1, listedOrExtra_of_le h.2 (List.subset_cons_self _ _) fun e he => ?_⟩
    rcases forgerOver_logged houter t q y hy e he with h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl (h' ▸ List.mem_cons_self))
    · exact Or.inr (Or.inr h')
  · rw [show (((callImplOver hash forgerOver answer (.inr (.inl request))).run f).run st).run =
        (((StateT.lift (staticOperators hash request) :
          StateT (List (unifSpec + HashSpec).Domain × Bool) (GameM _ C) _).run f).run st).run from rfl,
      run_lift_layers, simulateQ_map, StateT.run_map, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    refine ⟨(hoperators request st h.1).2 _ (mem_support_of_mem_support_simulateQ_run _ _ _ hy),
      listedOrExtra_of_le h.2 (fun _ h => h) fun e he => ?_⟩
    rcases log_of_isQueryBoundP_zero houter _ (hoperators request st h.1).1 q y hy e he with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inr h')
  · have e : (((callImplOver hash forgerOver answer (.inr (.inr request))).run f).run st).run =
        (fun r => (((r.1.1, (f.1, f.2 || r.1.2)), r.2), ∅)) <$> answer st request := by
      simp [callImplOver]
    rw [e, simulateQ_map, StateT.run_map, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    refine ⟨(hanswer st h.1 request).2 _ (mem_support_of_mem_support_simulateQ_run _ _ _ hy),
      listedOrExtra_of_le h.2 (fun _ h => h) fun e he => ?_⟩
    rcases log_of_isQueryBoundP_zero houter _ (hanswer st h.1 request).1 q y hy e he with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inr h')

/-- **The run invariant of a flag run.** In a world that logs only charged calls, each input that
the run of `flagCallRunOver` with `forgerOver` adds to the log is a listed hash call of the forger
or an extra input, when the honest pieces make no charged call and keep an invariant of the state
of the operators. -/
private theorem flagCallRunOver_listed (houter : LogsCharged D w outer log Extra)
    (hash : Tsig.Hash C (OracleComp (DeriveOverSpec (TopX C D)))) {α : Type}
    (makeTop : Tsig.Dealer C → OracleComp (DeriveOverSpec (TopX C D)) (GenTree × α))
    (answer : α → GenTree → Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (DeriveOverSpec (TopX C D)) ((TopSessionSpec C request × Bool) × Tsig.SignerState C))
    (B : TopForger HashSpec C) (Inv : Tsig.SignerState C → Prop)
    (hmake : ∀ st, Inv st → IsQueryBoundP (makeTop st.dealer) (ChargedOver D w) 0)
    (hcorrupt : ∀ st, Inv st → IsQueryBoundP ((corruptCoalition hash D).run st).run (ChargedOver D w) 0 ∧
      ∀ z ∈ support ((corruptCoalition hash D).run st).run, Inv z.1.2)
    (hoperators : ∀ request st, Inv st →
      IsQueryBoundP ((staticOperators hash request).run st).run (ChargedOver D w) 0 ∧
      ∀ z ∈ support ((staticOperators hash request).run st).run, Inv z.1.2)
    (hanswer : ∀ values top st, Inv st → ∀ request,
      IsQueryBoundP (answer values top st request) (ChargedOver D w) 0 ∧
      ∀ z ∈ support (answer values top st request), Inv z.2)
    (hcheck : ∀ out st x, Inv st →
      IsQueryBoundP (Tsig.checkForgery (Tsig.scheme C hash) out st x) (ChargedOver D w) 0)
    (out : Tsig.PublicOutput) (st : Tsig.SignerState C) (hst : Inv st) (s₀ : σ) :
    ∀ z ∈ support ((simulateQ outer (flagCallRunOver hash D forgerOver makeTop answer B out st)).run s₀),
      ListedOrExtra Extra (log s₀) z.1.2.1 (log z.2) := by
  intro z hz
  unfold flagCallRunOver at hz
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨⟨⟨top, values⟩, q₁⟩, hq₁, hz⟩ := hz
  have h₁ : ListedOrExtra Extra (log s₀) [] (log q₁) := fun e he =>
    (log_of_isQueryBoundP_zero houter _ (hmake st hst) s₀ _ hq₁ e he).imp_right Or.inr
  dsimp only at hz
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨⟨⟨⟨⟨forgery, calls, bound⟩, st'⟩, wlog⟩, q₂⟩, hp, hz⟩ := hz
  dsimp only at hz
  have h₂ : ListedOrExtra Extra (log s₀) calls (log q₂) := by
    rw [StateT.run_bind, StateT.run_bind, WriterT.run_bind', simulateQ_bind, StateT.run_bind,
      mem_support_bind_iff] at hp
    obtain ⟨y₁, hy₁, hp⟩ := hp
    rw [run_lift_layers, simulateQ_map, StateT.run_map, support_map] at hy₁
    obtain ⟨y₀, hy₀, rfl⟩ := hy₁
    have hinv₀ : Inv y₀.1.1.2 :=
      (hcorrupt st hst).2 _ (mem_support_of_mem_support_simulateQ_run _ _ _ hy₀)
    have hlog₀ : ListedOrExtra Extra (log s₀) [] (log y₀.2) :=
      listedOrExtra_of_le h₁ (fun _ h => h) fun e he =>
        (log_of_isQueryBoundP_zero houter _ (hcorrupt st hst).1 q₁ y₀ hy₀ e he).imp_right Or.inr
    rw [simulateQ_map, StateT.run_map, support_map] at hp
    obtain ⟨p', hp', e⟩ := hp
    have := simulateQ_run_layers_inv₃ outer (callImplOver hash forgerOver (answer values top))
      (fun f s q => Inv s ∧ ListedOrExtra Extra (log s₀) f.1 (log q))
      (fun t f s q h z hz => callImplOver_listed houter hash (answer values top) Inv hoperators
        (fun st hst => hanswer values top st hst) (log s₀) t f s q h z hz) _ _ _ _
      ⟨hinv₀, hlog₀⟩ hp'
    simp only [Prod.ext_iff] at e
    obtain ⟨e1, e2⟩ := e
    simp only [Prod.map] at e1
    rw [← e2, ← e1.1.1.2.1]
    exact this.2
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨⟨win, q₃⟩, hq₃, hz⟩ := hz
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  exact listedOrExtra_of_le h₂ (fun _ h => h) fun e he =>
    (log_of_isQueryBoundP_zero houter _ (hcheck out st _ hst) q₂ _ hq₃ e he).imp_right Or.inr

/-- **The run invariant of a flag body.** In a world that logs only charged calls, each input
that the run of `flagCallBodyOver` with `forgerOver` adds to the log is a listed hash call of the
forger or an extra input, when the top tree and the honest pieces make no charged call. -/
theorem flagCallBodyOver_listed (houter : LogsCharged D w outer log Extra)
    (hash : Tsig.Hash C (OracleComp (DeriveOverSpec (TopX C D)))) {α : Type}
    (makeTop : Tsig.Dealer C → OracleComp (DeriveOverSpec (TopX C D)) (GenTree × α))
    (answer : α → GenTree → Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (DeriveOverSpec (TopX C D)) ((TopSessionSpec C request × Bool) × Tsig.SignerState C))
    (B : TopForger HashSpec C) (publicParam : BitVec 128) (seeds : C.Term → Seed)
    (pairKeys : C.Pair → Seed) (Inv : Tsig.SignerState C → Prop)
    (htop : IsQueryBoundP (Tsig.topTree hash (Tsig.lanes2 publicParam) seeds) (ChargedOver D w) 0)
    (hstart : ∀ top : Tsig.TopTree, Inv ⟨⟨Tsig.lanes2 publicParam, seeds, pairKeys, top⟩, ∅,
      fun _ => none, fun _ => none⟩)
    (hmake : ∀ st, Inv st → IsQueryBoundP (makeTop st.dealer) (ChargedOver D w) 0)
    (hcorrupt : ∀ st, Inv st → IsQueryBoundP ((corruptCoalition hash D).run st).run (ChargedOver D w) 0 ∧
      ∀ z ∈ support ((corruptCoalition hash D).run st).run, Inv z.1.2)
    (hoperators : ∀ request st, Inv st →
      IsQueryBoundP ((staticOperators hash request).run st).run (ChargedOver D w) 0 ∧
      ∀ z ∈ support ((staticOperators hash request).run st).run, Inv z.1.2)
    (hanswer : ∀ values top st, Inv st → ∀ request,
      IsQueryBoundP (answer values top st request) (ChargedOver D w) 0 ∧
      ∀ z ∈ support (answer values top st request), Inv z.2)
    (hcheck : ∀ out st x, Inv st →
      IsQueryBoundP (Tsig.checkForgery (Tsig.scheme C hash) out st x) (ChargedOver D w) 0)
    (s₀ : σ) :
    ∀ z ∈ support ((simulateQ outer (flagCallBodyOver hash D forgerOver makeTop answer B publicParam
        seeds pairKeys)).run s₀), ListedOrExtra Extra (log s₀) z.1.2.2.1 (log z.2) := by
  intro z hz
  unfold flagCallBodyOver at hz
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨⟨top, q₁⟩, hq₁, hz⟩ := hz
  dsimp only at hz
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨⟨r, q₂⟩, hq₂, hz⟩ := hz
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  have h₁ := flagCallRunOver_listed houter hash makeTop answer B Inv hmake hcorrupt hoperators hanswer
    hcheck _ _ (hstart top) q₁ _ hq₂
  refine fun e he => ?_
  rcases h₁ e he with h | h | h
  · exact (log_of_isQueryBoundP_zero houter _ htop s₀ _ hq₁ e h).elim Or.inl (Or.inr ∘ Or.inr)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

section Worlds

variable {X : Type} [DecidableEq X] {τ : Type} (Dset : Set HashInput)
  (W : QueryImpl (DeriveSpec X) (StateT τ ProbComp)) (logOf : τ → List HashInput)

/-- A world with hidden calls whose step logs only the input of a byte call in `Dset`. -/
def DeriveLogsIn : Prop :=
  ∀ t s, ∀ z ∈ support ((W t).run s), ∀ e ∈ logOf z.2,
    e ∈ logOf s ∨ (t = .inl (.inr e) ∧ e ∈ Dset)

omit [DecidableEq X] in
/-- The real handler logs only byte inputs in the charged set. -/
theorem deriveLog_logsIn (enc : X → HashInput) :
    DeriveLogsIn Dset (deriveLogImpl enc Dset) Prod.snd := by
  intro t s z hz e he
  have hrun : (deriveLogImpl enc Dset t).run s =
      (fun r => (r.1, (r.2, deriveLogStep Dset t s.2))) <$> (deriveRealImpl enc t).run s.1 := by
    simp only [deriveLogImpl, QueryImpl.extendState, StateT.run_mk, bind_pure_comp]
  rw [hrun, support_map] at hz
  obtain ⟨r, -, rfl⟩ := hz
  rcases t with (n | b) | x
  · exact Or.inl he
  · dsimp only [deriveLogStep] at he
    by_cases hb : b ∈ Dset
    · simp only [hb, ↓reduceIte, List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact Or.inl he
      · exact Or.inr ⟨rfl, hb⟩
    · simp only [hb, ↓reduceIte] at he
      exact Or.inl he
  · exact Or.inl he

end Worlds

variable (D w) in
/-- An input of a hidden call off the matched cells. -/
def UnmatchedInput (v : SeedPriv C) (e : HashInput) : Prop :=
  ∃ x : TopX C D, ¬ TopMatched D x ∧ topEnc D v x = e

/-- A world on the matched cells that logs only the byte calls in `topDset` logs, after the
restriction, only the charged calls and the inputs of the unmatched hidden calls. -/
theorem logsCharged_restrict {τ : Type} (v : SeedPriv C)
    (W : QueryImpl (DeriveSpec {x // TopMatched D x}) (StateT τ ProbComp)) (logOf : τ → List HashInput)
    (hW : DeriveLogsIn (topDset D w) W logOf) :
    LogsCharged D w ((W ∘ₛ deriveRestrictImpl (topEnc D v) (TopMatched D)) ∘ₛ deriveOverImpl) logOf
      (UnmatchedInput D v) := by
  intro t s z hz e he
  rcases t with n | b | x
  · have h : ((W ∘ₛ deriveRestrictImpl (topEnc D v) (TopMatched D)) ∘ₛ deriveOverImpl) (.inl n) =
        W (.inl (.inl n)) := by
      simp [deriveOverImpl, deriveRestrictImpl]
    rw [h] at hz
    rcases hW (.inl (.inl n)) s z hz e he with h' | ⟨h', -⟩
    · exact Or.inl h'
    · cases h'
  · have h : ((W ∘ₛ deriveRestrictImpl (topEnc D v) (TopMatched D)) ∘ₛ deriveOverImpl) (.inr (.inl b)) =
        W (.inl (.inr b)) := by
      simp [deriveOverImpl, deriveRestrictImpl]
    rw [h] at hz
    rcases hW (.inl (.inr b)) s z hz e he with h' | ⟨h', h''⟩
    · exact Or.inl h'
    · cases h'
      exact Or.inr (Or.inl ⟨rfl, h''⟩)
  · by_cases hx : TopMatched D x
    · have h : ((W ∘ₛ deriveRestrictImpl (topEnc D v) (TopMatched D)) ∘ₛ deriveOverImpl) (.inr (.inr x)) =
          W (.inr ⟨x, hx⟩) := by
        simp [deriveOverImpl, deriveRestrictImpl, hx]
      rw [h] at hz
      rcases hW (.inr ⟨x, hx⟩) s z hz e he with h' | ⟨h', -⟩
      · exact Or.inl h'
      · cases h'
    · have h : ((W ∘ₛ deriveRestrictImpl (topEnc D v) (TopMatched D)) ∘ₛ deriveOverImpl) (.inr (.inr x)) =
          W (.inl (.inr (topEnc D v x))) := by
        simp [deriveOverImpl, deriveRestrictImpl, hx]
      rw [h] at hz
      rcases hW (.inl (.inr (topEnc D v x))) s z hz e he with h' | ⟨h', -⟩
      · exact Or.inl h'
      · cases h'
        exact Or.inr (Or.inr ⟨x, hx, rfl⟩)

end ThresholdLeanXmss.Dkg.TreeGeneration
