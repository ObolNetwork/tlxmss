module

public import ThresholdLeanXmssTest.Dkg.Solo
public import ThresholdLeanXmssDkg.Proofs.ReductionBudget.Roles

/-!
# The synchronous executor for one honest operator

The singleton path follows the loopback message at each exchange until the runner's fuel is
exhausted.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount

open ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

variable {ι κ E σ α : Type} {hs : OracleSpec ι} {gs : OracleSpec κ}
  {c : (unifSpec + hs).Domain → ℕ} {d : κ → ℕ}
abbrev SoloNetQueries.St (hs : OracleSpec ι) (E α : Type) := Step hs single E RealSpec α

open SoloNetQueries (St)

/-- Remaining obligations at a suspended singleton operator, after its local calls. -/
def stopPost (c : (unifSpec + hs).Domain → ℕ) (P : Option α → ℕ → ℕ → Prop) :
    St hs E α → ℕ → Prop
  | .done a, k => P a k 0
  | .wait out f, k => soloPaths c (f (fun _ => out onlyOperator)) fun a n r => P a (k+n) (1+r)
  | .call t _, _ => t.elim

/-- Advancing performs the prefix of local calls and leaves the remaining rounds at the stop. -/
theorem advancePost (oa : OracleComp (PartySpec hs single E RealSpec) (Option α))
    (P : Option α → ℕ → ℕ → Prop) (h : soloPaths c oa P) :
    Tracks c (advance oa) (stopPost c P) := by
  induction oa using OracleComp.inductionOn generalizing P with
  | pure a => exact tracks_pure _ h
  | query_bind t f ih =>
    rcases t with (t | out) | t
    · rw [advance_local_bind]
      refine Tracks.bind (tracks_query t (fun _ => rfl : ∀ _ : (unifSpec + hs) t, c t = c t)) ?_
      intro a k hk
      refine (ih a _ (h a)).weaken ?_
      intro st n hh
      subst k
      cases st with
      | done => exact hh
      | wait out f =>
        refine soloPaths_weaken hh ?_
        intro a m r hr
        simpa only [Nat.add_assoc] using hr
      | call t => exact t.elim
    · refine tracks_pure _ ?_
      change soloPaths c (f (fun _ => out onlyOperator)) (fun a n r => P a (0+n) (1+r))
      simpa only [Nat.zero_add] using (show soloPaths c (f (fun _ => out onlyOperator))
        (fun a n r => P a n (1+r)) from h)
    · exact t.elim

/-- Change the accumulated charge in a suspended postcondition. -/
theorem stop_shift {P R : Option α → ℕ → ℕ → Prop} {st : St hs E α} {k b : ℕ}
    (h : stopPost c P st k) (f : ∀ a n r, P a (k+n) r → R a (b+n) r) :
    stopPost c R st b := by
  cases st with
  | done a => exact f a 0 0 h
  | wait _ _ => exact soloPaths_weaken h (fun a n r => f a n (1+r))
  | call t => exact t.elim

/-- A singleton execution has an output path if every local oracle has an answer. -/
theorem solo_nonempty {β : Type} (ne : ∀ t, Nonempty ((unifSpec + hs) t))
    (oa : OracleComp (PartySpec hs single E RealSpec) β) {Q : β → ℕ → ℕ → Prop}
    (h : soloPaths c oa Q) : ∃ a n r, Q a n r := by
  induction oa using OracleComp.inductionOn generalizing Q with
  | pure a => exact ⟨a,0,0,h⟩
  | query_bind t f ih =>
    rcases t with (t | out) | t
    · let u := Classical.choice (ne t)
      obtain ⟨a,n,r,ha⟩ := ih u (h u)
      exact ⟨a,c t+n,r,ha⟩
    · obtain ⟨a,n,r,ha⟩ := ih _ h
      exact ⟨a,n,1+r,ha⟩
    · exact t.elim

/-- A traversal of the singleton calls its only function once. -/
theorem sequence_single {m : Type → Type} [Monad m] [LawfulMonad m] {β : Type}
    (f : single.Party → m β) : OverPermutation.sequenceFin f =
      (f onlyOperator >>= fun a => pure (fun _ : single.Party => a)) := by
  change OverPermutation.sequenceFin (n := 1) f = _
  simp only [OverPermutation.sequenceFin, pure_bind]
  apply bind_congr
  intro a
  congr 1
  funext i
  rw [only_eq i]
  rfl

/-- A role interpretation preserves the charged transcript including the value returned to its caller. -/
def HonestTracks (c : (unifSpec + hs).Domain → ℕ) (d : κ → ℕ)
    (ro : Roles hs (StateT σ (OracleComp gs))) : Prop :=
  ∀ {β : Type} (oa : OracleComp (unifSpec + hs) β) (P : β → ℕ → Prop),
    Tracks c oa P → ∀ s, Tracks d ((ro.honest oa).run s) (fun z n => P z.1 n)

variable (ro : Roles hs (StateT σ (OracleComp gs))) (hon : HonestTracks c d ro)
   (net : NetAdversary hs single E)
   (free : ∀ state sent s, ExactCalls d ((ro.adversary (net.round state sent)).run s) 0)
   (ne : ∀ t, Nonempty ((unifSpec + hs) t))

include hon free in
/-- A singleton round resumes its waiting computation with the loopback message. -/
theorem nextRound (state : net.State) (s : σ) (steps : single.Party → St hs E α)
    {out : Mail single E} {f : Mail single E → OracleComp (PartySpec hs single E RealSpec) (Option α)}
    (hw : steps onlyOperator = .wait out f)
    (P : St hs E α → ℕ → Prop)
    (h : Tracks c (advance (f fun _ => out onlyOperator)) P) :
    Tracks d ((stepRound ro noCoalition net state steps).run s) fun z k => P (z.1.2.1 onlyOperator) k := by
  have hall (i : single.Party) : steps i = .wait out f := (congrArg steps (only_eq i)).trans hw
  simp only [stepRound, StateT.run_bind, sequence_single, StateT.run_pure, noCoalition,
    Finset.notMem_empty, ite_false, hall, Step.delivered]
  refine Tracks.bind (free _ _ _) ?_
  rintro ⟨⟨state,sent⟩,s'⟩ k hk
  subst k
  simp only [Nat.zero_add, bind_assoc, pure_bind]
  refine Tracks.bind (hon _ _ h s') ?_
  intro z k hz
  exact tracks_pure _ (by simpa only [Nat.add_zero] using hz)

include hon free ne in
/-- A singleton transcript that finishes within the fuel has the same hash charge in the executor. -/
theorem executeRounds_single (fuel : ℕ) (state : net.State) (steps : single.Party → St hs E α)
    (s : σ) (P : Option α → ℕ → Prop)
    (h : stopPost c (fun a n r => P a n ∧ r ≤ fuel) (steps onlyOperator) 0) :
    Tracks d ((executeRounds ro noCoalition net fuel state steps).run s)
        fun z k => P (z.1.2 onlyOperator) k := by
  induction fuel generalizing state steps s P with
  | zero =>
    simp only [executeRounds, StateT.run_pure]
    refine tracks_pure _ ?_
    cases hw : steps onlyOperator with
    | done a =>
      change P (steps onlyOperator).output 0
      rw [hw] at h ⊢
      exact h.1
    | wait out f =>
      rw [hw] at h
      obtain ⟨_,_,r,_,hr⟩ := solo_nonempty ne _ h
      omega
    | call t => exact t.elim
  | succ fuel ih =>
    cases hw : steps onlyOperator with
    | done a =>
      have hd : ∀ i : single.Party, i ∉ (noCoalition : Coalition single).1 → (steps i).isDone := by
        intro i _
        rw [only_eq i, hw]
        trivial
      rw [executeRounds, ite_eq_left hd, StateT.run_pure]
      refine tracks_pure _ ?_
      change P (steps onlyOperator).output 0
      rw [hw] at h ⊢
      exact h.1
    | wait out f =>
      have hnd : ¬ ∀ i : single.Party, i ∉ (noCoalition : Coalition single).1 → (steps i).isDone := by
        intro hd
        have hh := hd onlyOperator (Finset.notMem_empty _)
        rw [hw] at hh
        exact hh
      simp only [executeRounds, hnd, ite_false, StateT.run_bind]
      rw [hw] at h
      have ha := advancePost _ _ h
      refine Tracks.bind (nextRound ro hon net free state s steps hw _ ha) ?_
      rintro ⟨⟨state',steps',sent⟩,s'⟩ k hk
      refine ih state' steps' s' (fun o n => P o (k+n)) ?_
      exact stop_shift hk fun a n r ha => ⟨by simpa using ha.1, by have := ha.2; omega⟩
    | call t => exact t.elim

include hon free ne in
/-- A successful singleton operator program takes its certified charge in the network phase. -/
theorem executePhase_single (fuel : ℕ) (state : net.State) (s : σ)
    (prog : single.Party → PartyM hs single E RealSpec α) {n r : ℕ} {P : α → Prop}
    (h : Solo c (prog onlyOperator) n r P) (hr : r ≤ fuel) :
    Tracks d ((executePhase ro noCoalition net fuel state prog).run s) fun z k =>
      ∃ a, z.1.2 onlyOperator = some a ∧ k = n ∧ P a := by
  simp only [executePhase, startSteps, sequence_single, noCoalition, Finset.notMem_empty,
    ite_false, StateT.run_bind, bind_assoc, pure_bind]
  refine Tracks.bind (hon _ _ (advancePost _ _ h) s) ?_
  rintro ⟨st,s'⟩ k hk
  refine executeRounds_single ro hon net free ne fuel state (fun _ => st) s' (fun o m => ∃ a, o = some a ∧ k+m=n ∧ P a) ?_
  refine stop_shift hk ?_
  rintro _ m t ⟨a,rfl,hm,ht,ha⟩
  exact ⟨⟨a,rfl,by simpa only [Nat.zero_add] using hm,ha⟩,ht ▸ hr⟩

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount
