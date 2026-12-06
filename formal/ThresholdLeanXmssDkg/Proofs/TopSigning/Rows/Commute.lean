module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Rows.Swap

/-!
# Computations that commute in the ideal world

Exchanging two computations preserves the joint law of their outputs and final state when one
makes only unlogged byte calls.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Mpc

open EthLib.Cryptography
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput ofFnInOrder)
open OracleComp OracleSpec

variable {X : Type} [DecidableEq X]

/-- **A computation that commutes with each run** of the ideal world, for the joint law of the
two outputs and the end state. -/
def Commutes (Dset : Set HashInput) {α : Type} (oa : OracleComp (DeriveSpec X) α) : Prop :=
  ∀ (β γ : Type) [MeasurableSpace γ] (ob : OracleComp (DeriveSpec X) β) (s : DeriveState X)
    (f : α → β → DeriveState X → ProbComp γ),
    𝒟[(simulateQ (deriveIdealImpl Dset) oa).run s >>= fun z =>
        (simulateQ (deriveIdealImpl Dset) ob).run z.2 >>= fun w => f z.1 w.1 w.2] =
      𝒟[(simulateQ (deriveIdealImpl Dset) ob).run s >>= fun w =>
        (simulateQ (deriveIdealImpl Dset) oa).run w.2 >>= fun z => f z.1 w.1 z.2]

variable {Dset : Set HashInput}

/-- Returning a fixed value commutes with every run. -/
theorem commutes_pure {α : Type} (a : α) : Commutes Dset (pure a : OracleComp (DeriveSpec X) α) := by
  intro β γ _ ob s f
  simp only [simulateQ_pure, StateT.run_pure, pure_bind]

/-- A byte query outside the logged set commutes with every run. -/
theorem commutes_byte (t₀ : HashInput) (h₀ : t₀ ∉ Dset) :
    Commutes Dset ((DeriveSpec X).query (.inl (.inr t₀)) : OracleComp (DeriveSpec X) HashOutput) := by
  intro β γ _ ob s f
  simp only [simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query, id_map]
  exact deriveIdeal_byte_swap t₀ h₀ ob s fun u b st => f u b st

/-- Sequencing computations that each commute with every run preserves this property. -/
theorem commutes_bind {α δ : Type} {oa : OracleComp (DeriveSpec X) α}
    {k : α → OracleComp (DeriveSpec X) δ} (hoa : Commutes Dset oa) (hk : ∀ a, Commutes Dset (k a)) :
    Commutes Dset (oa >>= k) := by
  intro β γ _ ob s f
  simp only [simulateQ_bind, StateT.run_bind, bind_assoc]
  rw [evalDist_bind_congr_of_support _ _ _ fun y _ => hk y.1 _ _ ob y.2 f]
  exact hoa _ _ ob s fun a b st => (simulateQ (deriveIdealImpl Dset) (k a)).run st >>= fun z => f z.1 b z.2

/-- **The interchange of commuting second parts.** If each second part `B j a` commutes with each
run, the entries `A j >>= B j` in order have the law of all first parts in order and then all
second parts in order, before each continuation, for the law of the output and the end state. -/
theorem deriveIdeal_ofFnInOrder_interchange {α β δ : Type} [MeasurableSpace (δ × DeriveState X)] :
    ∀ (n : ℕ) (A : Fin n → OracleComp (DeriveSpec X) α) (B : Fin n → α → OracleComp (DeriveSpec X) β),
      (∀ j a, Commutes Dset (B j a)) → ∀ (k : Vector β n → OracleComp (DeriveSpec X) δ) (s : DeriveState X),
      𝒟[(simulateQ (deriveIdealImpl Dset) (ofFnInOrder n (fun j => A j >>= B j) >>= k)).run s] =
        𝒟[(simulateQ (deriveIdealImpl Dset)
          (ofFnInOrder n A >>= fun v => ofFnInOrder n (fun j => B j v[j]) >>= k)).run s]
  | 0, A, B, _, k, s => by
    simp only [HashSig.ofFnInOrder_zero, pure_bind]
  | n + 1, A, B, hB, k, s => by
    have ih := deriveIdeal_ofFnInOrder_interchange (α := α) (β := β) (δ := δ) n (fun i => A i.succ) (fun i => B i.succ)
      fun i => hB i.succ
    simp only [simulateQ_bind, StateT.run_bind] at ih
    simp only [HashSig.ofFnInOrder_succ, bind_assoc, pure_bind, simulateQ_bind, StateT.run_bind]
    refine evalDist_bind_congr_of_support _ _ _ fun y _ => ?_
    refine (evalDist_bind_congr_of_support _ _ _ fun h _ =>
      ih (fun t => k ((#v[h.1] ++ t).cast (Nat.add_comm 1 n))) h.2).trans ?_
    refine (hB 0 y.1 _ _ (ofFnInOrder n fun i => A i.succ) y.2 fun h v st =>
      (simulateQ (deriveIdealImpl Dset) (ofFnInOrder n fun i => B i.succ v[i])).run st >>= fun t =>
        (simulateQ (deriveIdealImpl Dset) (k ((#v[h] ++ t.1).cast (Nat.add_comm 1 n)))).run t.2).trans ?_
    refine evalDist_bind_congr_of_support _ _ _ fun v _ => ?_
    have e0 : ((#v[y.1] ++ v.1).cast (Nat.add_comm 1 n))[(0 : Fin (n + 1))] = y.1 := by
      simp [Fin.getElem_fin]
    have es : ∀ i : Fin n, ((#v[y.1] ++ v.1).cast (Nat.add_comm 1 n))[i.succ] = v.1[i] := by
      intro i
      simp [Fin.getElem_fin]
    simp only [e0, es]

end ThresholdLeanXmss.Dkg.TreeGeneration
