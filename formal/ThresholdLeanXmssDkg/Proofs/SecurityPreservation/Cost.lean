module

public import ThresholdLeanXmssDkg.Proofs.Reduction

/-!
# The cost calculus of the forger of the setup

The cost of a program is the worst-case charge on its path (`PFunctor.FreeM.costWith`), in `ℕ∞`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open PFunctor.FreeM (costWith cost costWith_mono costWith_le_cost_add)

noncomputable section

namespace ThresholdLeanXmss.Dkg

attribute [local instance] Classical.propDecidable

variable {C : Committee}

/-! ## Worst-case costs -/

section Generic

variable {ι : Type} {spec : OracleSpec.{0, 0} ι}

theorem costWith_query_bind {α : Type} (c : ι → ℕ∞) (t : ι) (f : spec t → OracleComp spec α)
    (k : α → ℕ∞) :
    costWith c (liftM (spec.query t) >>= f) k = c t + ⨆ u, costWith c (f u) k :=
  rfl

/-- A constant added to the leaf cost adds at most that constant. -/
private theorem costWith_add_le {α : Type} (c : ι → ℕ∞) (x : OracleComp spec α) (k : α → ℕ∞) (r : ℕ∞) :
    costWith c x (fun a => k a + r) ≤ costWith c x k + r := by
  induction x using OracleComp.inductionOn with
  | pure a => exact le_rfl
  | query_bind t f ih =>
    rw [costWith_query_bind, costWith_query_bind, add_assoc]
    gcongr
    exact iSup_le fun u => (ih u).trans
      (add_le_add (le_iSup (fun u => costWith c (f u) k) u) le_rfl)

theorem cost_bind_le_add {α β : Type} {c : ι → ℕ∞} {x : OracleComp spec α}
    {f : α → OracleComp spec β} {n m : ℕ∞} (hx : cost c x ≤ n) (hf : ∀ a, cost c (f a) ≤ m) :
    cost c (x >>= f) ≤ n + m := by
  rw [cost, PFunctor.FreeM.costWith_bind']
  exact (costWith_le_cost_add x _).trans (add_le_add hx (iSup_le hf))

theorem cost_pure_le {α : Type} (c : ι → ℕ∞) (a : α) (n : ℕ∞) :
    cost c (pure a : OracleComp spec α) ≤ n := by
  simp [cost]

theorem cost_map_le {α β : Type} {c : ι → ℕ∞} {x : OracleComp spec α} (f : α → β) {n : ℕ∞}
    (hx : cost c x ≤ n) : cost c (f <$> x) ≤ n := by
  rw [map_eq_bind_pure_comp]
  refine (cost_bind_le_add (m := 0) hx fun a => cost_pure_le c (f a) 0).trans ?_
  simp

theorem cost_query_le {c : ι → ℕ∞} (t : ι) :
    cost c (liftM (spec.query t) : OracleComp spec _) ≤ c t := by
  have h := costWith_query_bind (spec := spec) c t Pure.pure fun _ => 0
  simp only [bind_pure] at h
  rw [cost, h]
  simp

/-- A count of the queries of a class is a bound on the worst-case cost of the indicator. -/
theorem isQueryBoundP_iff_cost_le {α : Type} (oa : OracleComp spec α) (p : ι → Prop)
    [DecidablePred p] (n : ℕ) :
    IsQueryBoundP oa p n ↔ cost (fun t => ((if p t then 1 else 0 : ℕ) : ℕ∞)) oa ≤ n :=
  (isQueryBoundP_iff_isChargeBound p oa n).trans PFunctor.FreeM.isChargeBound_iff_cost_natCast_le

end Generic

/-! ## Programs on one state -/

section State

variable {ι σ : Type} {spec : OracleSpec.{0, 0} ι} (c : ι → ℕ∞)

/-- `m` costs at most `B` from every state, with the leaf cost `k`. -/
def StCost {α : Type} (m : StateT σ (OracleComp spec) α) (k : α → ℕ∞) (B : ℕ∞) : Prop :=
  ∀ s, costWith c (m.run s) (fun p => k p.1) ≤ B

namespace StCost

variable {c} {α β : Type}

theorem mono {m : StateT σ (OracleComp spec) α} {k k' : α → ℕ∞} {B B' : ℕ∞}
    (h : StCost c m k B) (hk : ∀ a, k' a ≤ k a) (hB : B ≤ B') : StCost c m k' B' := fun s =>
  (costWith_mono _ fun p : α × σ => hk p.1).trans ((h s).trans hB)

theorem pure (a : α) (k : α → ℕ∞) : StCost c (Pure.pure a : StateT σ (OracleComp spec) α) k (k a) :=
  fun _ => le_rfl

theorem bind {m : StateT σ (OracleComp spec) α} {f : α → StateT σ (OracleComp spec) β}
    {K : α → ℕ∞} {k : β → ℕ∞} {B : ℕ∞} (h : StCost c m K B) (hf : ∀ a, StCost c (f a) k (K a)) :
    StCost c (m >>= f) k B := fun s => by
  rw [StateT.run_bind, PFunctor.FreeM.costWith_bind']
  exact (costWith_mono _ fun p : α × σ => hf p.1 p.2).trans (h s)

theorem frame {m : StateT σ (OracleComp spec) α} {k : α → ℕ∞} {B : ℕ∞} (h : StCost c m k B)
    (r : ℕ∞) : StCost c m (fun a => k a + r) (B + r) := fun s =>
  (costWith_add_le _ _ _ r).trans (add_le_add (h s) le_rfl)

theorem lift {x : OracleComp spec α} {k : α → ℕ∞} {B : ℕ∞} (h : costWith c x k ≤ B) :
    StCost c (liftM x : StateT σ (OracleComp spec) α) k B := fun s => by
  change costWith c (x >>= fun a => Pure.pure (a, s)) _ ≤ B
  rw [PFunctor.FreeM.costWith_bind']
  exact h

theorem get (k : σ → ℕ∞) (B : ℕ∞) (h : ∀ s, k s ≤ B) :
    StCost c (MonadState.get : StateT σ (OracleComp spec) σ) k B := fun s => h s

theorem modify (f : σ → σ) (B : ℕ∞) :
    StCost c (modify f : StateT σ (OracleComp spec) PUnit) (fun _ => B) B := fun _ => le_rfl

/-- A program through a stateful handler costs at most the charges `d` of its calls, when each
step costs at most its charge. -/
theorem simulateQ {κ : Type} {spec' : OracleSpec.{0, 0} κ}
    (impl : QueryImpl spec' (StateT σ (OracleComp spec))) (d : κ → ℕ∞)
    (hstep : ∀ t, StCost c (impl t) (fun _ => 0) (d t)) (k : α → ℕ∞) (oa : OracleComp spec' α) :
    StCost c (simulateQ impl oa) k (costWith d oa k) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa using pure (c := c) (σ := σ) a k
  | query_bind t f ih =>
    rw [simulateQ_query_bind, costWith_query_bind]
    change StCost c (impl t >>= fun u => _root_.simulateQ impl (f u)) k _
    refine bind (K := fun u => costWith d (f u) k) ?_ ih
    refine ((hstep t).frame (⨆ u, costWith d (f u) k)).mono (fun u => ?_) le_rfl
    simpa using le_iSup (fun u => costWith d (f u) k) u

/-- The steps of `sequenceFin` add their costs. -/
theorem sequenceFin (R : β → ℕ∞) :
    ∀ {N : ℕ} (g : Fin N → StateT σ (OracleComp spec) β) (B : Fin N → ℕ∞),
      (∀ i, StCost c (g i) R (B i)) →
      StCost c (OverPermutation.sequenceFin g) (fun st => ∑ i, R (st i)) (∑ i, B i)
  | 0, g, B, _ => by
    rw [OverPermutation.sequenceFin]
    simpa using pure (c := c) (σ := σ) (Fin.elim0 : Fin 0 → β) (fun st => ∑ i, R (st i))
  | N + 1, g, B, h => by
    rw [OverPermutation.sequenceFin, Fin.sum_univ_succ]
    refine bind (K := fun a => R a + ∑ i : Fin N, B i.succ) ?_ fun a => ?_
    · exact (h 0).frame _
    · refine bind (K := fun tail => ∑ i : Fin N, R (tail i) + R a)
        (((sequenceFin R (fun i => g i.succ) (fun i => B i.succ) fun i => h i.succ).frame
          (R a)).mono (fun _ => le_rfl) (le_of_eq (add_comm _ _))) fun tail => ?_
      refine (pure _ _).mono (fun _ => le_rfl) (le_of_eq ?_)
      rw [Fin.sum_univ_succ, add_comm]
      rfl

theorem cost_le {m : StateT σ (OracleComp spec) α} {B : ℕ∞} (h : StCost c m (fun _ => 0) B)
    (s : σ) : cost c (m.run s) ≤ B :=
  h s

end StCost

end State

/-! ## The phases on the network -/

section Network

variable {ι : Type} {hs : OracleSpec ι} {E : Type}

/-- The charge of a call of an operator program, from the charge `hc` of its local calls.
A round costs nothing. -/
def partyCost (hc : (unifSpec + hs).Domain → ℕ) : (PartySpec hs C E RealSpec).Domain → ℕ
  | .inl (.inl t) => hc t
  | _ => 0

/-- The cost of an operator program. -/
abbrev partyCharge (hc : (unifSpec + hs).Domain → ℕ) (t : (PartySpec hs C E RealSpec).Domain) :
    ℕ∞ := partyCost hc t

/-- The most that the rest of a stopped program can cost. -/
def rest (hc : (unifSpec + hs).Domain → ℕ) {α : Type} : Step hs C E RealSpec α → ℕ∞
  | .wait _ k => ⨆ inbox, cost (partyCharge hc) (k inbox)
  | _ => 0

/-- Advancing a program to its next round costs the local calls on the way, and leaves the rest. -/
private theorem costWith_advance (hc : (unifSpec + hs).Domain → ℕ) {α : Type}
    (p : OracleComp (PartySpec hs C E RealSpec) (Option α)) :
    costWith (fun t => (hc t : ℕ∞)) (advance p) (rest hc) ≤ cost (partyCharge hc) p := by
  induction p using OracleComp.inductionOn with
  | pure out => exact zero_le
  | query_bind t f ih =>
    rcases t with (q | outbox) | input
    · change costWith _ (liftM ((unifSpec + hs).query q) >>= fun r => advance (f r)) (rest hc) ≤
        cost (partyCharge hc) (liftM ((PartySpec hs C E RealSpec).query (.inl (.inl q))) >>= f)
      rw [costWith_query_bind, cost, costWith_query_bind]
      exact add_le_add le_rfl (iSup_mono ih)
    · change rest hc (Step.wait outbox f) ≤
        cost (partyCharge hc) (liftM ((PartySpec hs C E RealSpec).query (.inl (.inr outbox))) >>= f)
      rw [cost, costWith_query_bind]
      simp [rest, cost]
    · exact input.elim

variable {σ κ : Type} {spec : OracleSpec.{0, 0} κ} {c : κ → ℕ∞}
  {Ro : Roles hs (StateT σ (OracleComp spec))}
  {ac hc : (unifSpec + hs).Domain → ℕ}
  (hadv : ∀ {β : Type} (oa : OracleComp (unifSpec + hs) β) (k : β → ℕ∞),
    StCost c (Ro.adversary oa) k (costWith (fun t => (ac t : ℕ∞)) oa k))
  (hhon : ∀ {β : Type} (oa : OracleComp (unifSpec + hs) β) (k : β → ℕ∞),
    StCost c (Ro.honest oa) k (costWith (fun t => (hc t : ℕ∞)) oa k))

include hhon in
private theorem stCost_honest_advance {α : Type} (p : OracleComp (PartySpec hs C E RealSpec) (Option α)) :
    StCost c (Ro.honest (advance p)) (rest hc) (cost (partyCharge hc) p) :=
  (hhon _ _).mono (fun _ => le_rfl) (costWith_advance hc p)

variable (D : Coalition C) (A : NetAdversary hs C E) (step : ℕ)
  (hround : ∀ state sent, cost (fun t => (ac t : ℕ∞)) (A.round state sent) ≤ step)

include hadv hhon hround in
/-- One round costs one round of the adversary and spends the rests of the honest programs. -/
theorem stepRound_cost {α : Type} (state : A.State) (steps : C.Party → Step hs C E RealSpec α) :
    StCost c (stepRound Ro D A state steps) (fun r => ∑ j, rest hc (r.2.1 j))
      (step + ∑ j, rest hc (steps j)) := by
  unfold stepRound
  refine StCost.bind (K := fun _ => ∑ j, rest hc (steps j)) ((hadv _ _).mono (fun _ => le_rfl)
    ((costWith_le_cost_add _ _).trans (add_le_add (hround _ _) iSup_const_le))) fun r => ?_
  obtain ⟨state', sent⟩ := r
  dsimp only
  refine StCost.bind (K := fun st => ∑ j, rest hc (st j))
    (StCost.sequenceFin (rest hc) _ _ fun j => ?_) fun st => StCost.pure _ _
  cases hs : steps j with
  | done out => exact StCost.pure _ _
  | call input k => exact input.elim
  | wait outbox k =>
    dsimp only
    split_ifs
    · exact (StCost.pure _ _).mono (fun _ => le_rfl) zero_le
    · exact (stCost_honest_advance hhon _).mono (fun _ => le_rfl)
        (le_iSup (fun inbox => cost (partyCharge hc) (k inbox)) _)

include hadv hhon hround in
/-- At most `fuel` rounds cost `fuel` rounds of the adversary and the rests of the honest
programs. -/
theorem executeRounds_cost {α : Type} :
    ∀ (fuel : ℕ) (state : A.State) (steps : C.Party → Step hs C E RealSpec α),
      StCost c (executeRounds Ro D A fuel state steps) (fun _ => 0)
        (fuel * step + ∑ j, rest hc (steps j))
  | 0, state, steps => (StCost.pure _ _).mono (fun _ => le_rfl) zero_le
  | fuel + 1, state, steps => by
    unfold executeRounds
    split_ifs
    · exact (StCost.pure _ _).mono (fun _ => le_rfl) zero_le
    refine StCost.bind (K := fun r => ∑ j, rest hc (r.2.1 j) + fuel * step)
      (((stepRound_cost hadv hhon D A step hround state steps).frame _).mono (fun _ => le_rfl)
        (le_of_eq ?_)) fun r => ?_
    · push_cast
      ring
    obtain ⟨state', steps', sent⟩ := r
    exact (executeRounds_cost fuel state' steps').mono (fun _ => le_rfl)
      (le_of_eq (add_comm _ _))

include hhon in
/-- The first steps of the honest programs cost the programs up to their first rounds. -/
theorem startSteps_cost {α : Type} (program : C.Party → PartyM hs C E RealSpec α) :
    StCost c (startSteps Ro D program) (fun st => ∑ j, rest hc (st j))
      (∑ j, if j ∈ D.1 then 0 else cost (partyCharge hc) (program j).run) := by
  unfold startSteps
  refine StCost.sequenceFin (rest hc) _ _ fun j => ?_
  split_ifs
  · exact StCost.pure _ _
  · exact stCost_honest_advance hhon _

end Network

end ThresholdLeanXmss.Dkg
