module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Rounds.Hit

/-!
# State of a top session game in the random-oracle model

A single handler carries the flags, operator state, log and hash cache through the forger run.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.SufCma (runIn)

variable {C : Committee}

section Flat

variable {ι : Type} {spec : OracleSpec ι} {σ τ β : Type}

/-- The flags, the operator state, the log and the cache as one state. -/
abbrev FlatState (σ τ β : Type) := σ × τ × List β × HashSpec.QueryCache

/-- The output of a run in the random-oracle model, read on the one state, after the log `log`. -/
def flatOut {α : Type} (log : List β) (r : (((α × σ) × τ) × List β) × HashSpec.QueryCache) :
    α × FlatState σ τ β :=
  (r.1.1.1.1, r.1.1.1.2, r.1.1.2, log ++ r.1.2, r.2)

/-- A handler into a game monad with flags, run in the random-oracle model, as a handler on one
state. -/
def flatImpl (impl : QueryImpl spec (StateT σ (StateT τ (WriterT (List β) (OracleComp (unifSpec + HashSpec)))))) :
    QueryImpl spec (StateT (FlatState σ τ β) ProbComp) :=
  fun t => StateT.mk fun x => flatOut x.2.2.1 <$>
    (simulateQ HashSpec.romImpl ((((impl t).run x.1).run x.2.1).run)).run x.2.2.2

/-- A simulation into a game monad with flags, run in the random-oracle model, is the simulation of
the handler on one state. -/
theorem run_simulateQ_flatImpl
    (impl : QueryImpl spec (StateT σ (StateT τ (WriterT (List β) (OracleComp (unifSpec + HashSpec))))))
    {α : Type} (oa : OracleComp spec α) (x : FlatState σ τ β) :
    flatOut x.2.2.1 <$> (simulateQ HashSpec.romImpl ((((simulateQ impl oa).run x.1).run x.2.1).run)).run x.2.2.2 =
      (simulateQ (flatImpl impl) oa).run x := by
  induction oa using OracleComp.inductionOn generalizing x with
  | pure a =>
      obtain ⟨s, u, l, c⟩ := x
      simp [flatOut]
  | query_bind t oa ih =>
      obtain ⟨s, u, l, c⟩ := x
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind, WriterT.run_bind', map_bind]
      simp only [flatImpl, StateT.run_mk, bind_map_left]
      refine bind_congr fun a => ?_
      change _ = (simulateQ (flatImpl impl) (oa a.1.1.1.1)).run (a.1.1.1.2, a.1.1.2, l ++ a.1.2, a.2)
      rw [← ih (a.1.1.1.1) (a.1.1.1.2, a.1.1.2, l ++ a.1.2, a.2)]
      simp only [simulateQ_map, StateT.run_map, Functor.map_map]
      refine congrArg (· <$> _) (funext fun r => ?_)
      simp [flatOut, List.append_assoc]

/-- A stepwise bound until a bad state bounds the continued run when the larger event includes
every continuation from a bad state. -/
theorem prEvent_bind_le_of_dominatedUntilBad {ι : Type} {spec : OracleSpec ι} {σ α γ : Type}
    {impl₁ impl₂ : QueryImpl spec (StateT σ ProbComp)} {inv bad : σ → Prop}
    (h : QueryImpl.DominatedUntilBad impl₁ impl₂ id inv bad) (hinv : QueryImpl.PreservesInv impl₁ inv)
    (hbad : QueryImpl.PreservesInv impl₁ bad) (oa : OracleComp spec α) (s : σ) (hs : inv s)
    (k : α × σ → ProbComp γ) (P Q : γ → Prop) (hPQ : ∀ y, P y → Q y)
    (hk : ∀ z, bad z.2 → ∀ y ∈ support (k z), Q y) :
    Pr{let y ← (simulateQ impl₂ oa).run s >>= k}[P y] ≤
      Pr{let y ← (simulateQ impl₁ oa).run s >>= k}[Q y] := by
  have hpoint : ∀ x : α × σ, ¬ bad x.2 →
      Pr{let z ← (simulateQ impl₁ oa).run s}[z = x] ≤ Pr{let z ← (simulateQ impl₂ oa).run s}[z = x] := by
    intro x hx
    refine le_trans (le_of_eq (prEvent_congr _ _ _ fun z => ?_))
      (h.prEvent_simulateQ_run_map_and_not_bad_le hinv hbad oa s hs (· = x))
    constructor
    · rintro rfl
      exact ⟨rfl, hx⟩
    · rintro ⟨hz, -⟩
      exact hz
  have hnot : Pr{let y ← (simulateQ impl₁ oa).run s >>= k}[¬ Q y] ≤
      Pr{let y ← (simulateQ impl₂ oa).run s >>= k}[¬ P y] := by
    rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
    refine tsum_le_tsum fun x => ?_
    by_cases hb : bad x.2
    · have h0 : Pr{let y ← k x}[¬ Q y] = 0 := (prEvent_eq_zero_iff _ _).2 fun y hy hq => hq (hk x hb y hy)
      rw [h0, mul_zero]
      exact zero_le
    · exact mul_le_mul' (hpoint x hb) (prEvent_mono _ _ _ fun y hy hp => hy (hPQ y hp))
  have hP := prEvent_not_eq_one_sub (α := γ) ((simulateQ impl₂ oa).run s >>= k) P
  have hQ := prEvent_not_eq_one_sub (α := γ) ((simulateQ impl₁ oa).run s >>= k) Q
  rw [hP, hQ] at hnot
  have h1 : Pr{let y ← (simulateQ impl₂ oa).run s >>= k}[P y] ≤ 1 := prEvent_le_one _
  have h2 : Pr{let y ← (simulateQ impl₁ oa).run s >>= k}[Q y] ≤ 1 := prEvent_le_one _
  calc Pr{let y ← (simulateQ impl₂ oa).run s >>= k}[P y]
      = 1 - (1 - Pr{let y ← (simulateQ impl₂ oa).run s >>= k}[P y]) :=
        (ENNReal.sub_sub_cancel one_ne_top h1).symm
    _ ≤ 1 - (1 - Pr{let y ← (simulateQ impl₁ oa).run s >>= k}[Q y]) := tsub_le_tsub_left hnot 1
    _ = _ := ENNReal.sub_sub_cancel one_ne_top h2

end Flat

end ThresholdLeanXmss.Dkg.TreeGeneration
