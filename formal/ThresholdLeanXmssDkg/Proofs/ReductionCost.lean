module

public import ThresholdLeanXmssDkg.Proofs.Reduction

/-!
# Counting calls of the signing reduction

Lifting a setup computation preserves its hash count. A sequence of forger actions costs at most
the sum of their query bounds.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.Hash.Keccak (Lanes2 digestEquiv)
open OracleComp OracleSpec

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-! ## A count through a handler with two states -/

/-- No program has a query of the empty class. -/
theorem isQueryBoundP_false {κ : Type} {sp : OracleSpec κ} {α : Type} (oa : OracleComp sp α) :
    IsQueryBoundP oa (fun _ => False) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind t k ih => exact (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl id, fun u =>
      by simp⟩

/-! ## The emulated setup makes no operator request -/

/-- A computation of the emulated setup makes its hash calls as the forger. -/
theorem toForger_hash {α : Type} (x : OracleComp SetupSpec α) (n : ℕ)
    (h : IsQueryBoundP x (fun t => t.isRight) n) :
    IsQueryBoundP (simulateQ (toForger (C := C)) x) (Tsig.IsAdversaryHash HashSpec C) n :=
  IsQueryBoundP.simulateQ_of_step h
    (fun t _ => (isQueryBoundP_query_iff (spec := ForgerSpec C) _
        (.inl t) 1).2 fun _ => Nat.one_pos)
    fun t ht => (isQueryBoundP_query_iff (spec := ForgerSpec C) _ (.inl t) 0).2 fun h => by
      rcases t with n | x
      · exact h.elim
      · exact absurd rfl ht

variable (w : ForgerWorld hs C) (D : Coalition C) [Field E] [Algebra Bit E] (K : Constants C E)
  (circuits : Circuits) (settings : Settings) (runLimit : ℕ)

/-! ## The request bound of the forger -/

/-- A list of steps of the forger makes at most the sum of the counts of its steps. -/
theorem isQueryBoundP_run_mapM {α β : Type} {q : (ForgerSpec C).Domain → Prop} [DecidablePred q]
    (f : α → TableM C β) (weight : α → ℕ) (hf : ∀ a u, IsQueryBoundP ((f a).run u) q (weight a))
        (l : List α)
    (u : TableState C) : IsQueryBoundP ((l.mapM f).run u) q (l.map weight).sum := by
  induction l generalizing u with
  | nil => simp
  | cons a l ih =>
      simp only [List.mapM_cons, StateT.run_bind, StateT.run_pure, List.map_cons, List.sum_cons]
      exact isQueryBoundP_bind (hf a u) fun y _ =>
        (isQueryBoundP_bind (ih y.2) fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)

end ThresholdLeanXmss.Dkg
