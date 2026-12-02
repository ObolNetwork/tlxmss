module

public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.LazyInvariant

/-!
# The order tests of the lazy completion

A simulator that completes an exposing point after the share is wrong.
A sweep after the keys in the same step gives the same answer.
A sweep that waits for a later query is wrong.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Tprf

open OracleComp OracleSpec
open EthLib.Cryptography EthLib.Cryptography.Xmss
open Tsig (Point)

variable {C : Committee}

/-- The keys of a corruption are the keys of the master key before the sweep.

The keys read only the master key.
So a sweep after the keys in the same step gives the same answer. -/
theorem corrupt_answer (st : LazyState C × Log C) (i : C.Party) :
    ∀ r ∈ support ((lazyWorld C).step st (.inr (.corrupt i))),
      (r.1 : Option (OperatorKeys C)) = (st.2.step true (.corrupt i)).map fun _ => st.1.master.keys i := by
  intro r hr
  simp only [TableWorld.step] at hr
  split at hr
  · next hnext =>
    simp only [mem_support_pure_iff] at hr
    subst hr
    rw [hnext]
    rfl
  · next next hnext =>
    simp only [support_bind, Set.mem_iUnion, mem_support_pure_iff] at hr
    obtain ⟨⟨u, s1⟩, h1, hr⟩ := hr
    revert s1
    dsimp only [lazyWorld_State, lazyWorld_expose, lazyWorld_master]
    intro s1 h1 hr
    subst hr
    simp only [lazyExpose, StateT.run_bind, StateT.run_get, pure_bind] at h1
    rw [hnext, (sweep_spec _ _ _ _ h1).1]
    rfl

/-- The committee with `t = 2` and three operators. -/
def committee2 : Committee := ⟨2, by decide⟩

/-- Operator `a` of `committee2`. -/
def party2 (a : Fin 3) : committee2.Party := a

/-- The term `{a}` of `committee2`. -/
def term2 (a : Fin 3) : committee2.Term := ⟨{party2 a}, rfl⟩

/-- The quorum `{a, b}` of `committee2`. -/
def quorum2 (a b : Fin 3) (h : a ≠ b) : committee2.Quorum := ⟨{party2 a, party2 b}, Finset.card_pair h⟩

/-- With `t = 2`, two legal shares under one context read every term of `x`, the share of operator
1 in `{1, 2}` and then the share of operator 0 in `{0, 1}`. The second share exposes `x`. So a
completion after the second share finds no term with no value, and `F(x)` is not `f(x)`. -/
theorem shares_read_all_terms :
    ∀ T : committee2.Term,
      T ∈ Tsig.L (quorum2 1 2 (by decide)) (party2 1) ∨ T ∈ Tsig.L (quorum2 0 1 (by decide)) (party2 0) := by
  decide +kernel

/-- Before the second share, the only free term is `{1}`. It is hidden with no corrupt operator,
and it contains the operator of the first share. The second share reads it. In `step_spec` the term
with no value comes from `LazyState.History.free` on the state before the share. That is the
premise of the last conjunct of `complete_spec`. -/
theorem free_term_before_second_share :
    (∀ T : committee2.Term, (∅ : Finset committee2.Party) ⊆ T.1 →
      ({party2 1} : Finset committee2.Party) ⊆ T.1 → T = term2 1) ∧ term2 1 ∈ Tsig.L (quorum2 0 1 (by decide)) (party2 0) := by
  decide +kernel

/-- For a sweep that waits, the share of operator 0 in `{0, 1}` reads every term but `{0}`. After
the corruption of operator 1, the point is exposed, `{0}` is not hidden, and operator 1 holds it. -/
theorem waiting_sweep_reads_last_term :
    (∀ T : committee2.Term, T ∈ Tsig.L (quorum2 0 1 (by decide)) (party2 0) ↔ T ≠ term2 0) ∧
      ¬Hidden {party2 1} (term2 0) ∧ party2 1 ∈ committee2.holders (term2 0) ∧
      committee2.t ≤ ({party2 1} ∪ {party2 0} : Finset committee2.Party).card := by
  unfold Hidden
  decide +kernel

end ThresholdLeanXmss.Tprf
