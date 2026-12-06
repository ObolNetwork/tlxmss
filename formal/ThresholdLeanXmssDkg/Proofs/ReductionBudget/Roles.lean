module

public import ThresholdLeanXmssDkg.Proofs.ReductionBudget.ForwardedCalls
public import ThresholdLeanXmssDkg.Proofs.Dealer.DeliveredCeremony

/-!
# Counting a two-role program through the byte table

Erasing the role labels preserves its possible outputs.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec PFunctor.FreeM

attribute [local instance] Classical.propDecidable

variable {C : Committee} (aes : Aes)
/-- The coins and stream oracle shared by the honest and adversarial roles. -/
abbrev RoleWorld := unifSpec + StreamWorld HashSpec C
/-- Queries of either role that reach the byte oracle. -/
abbrev forwardedRoleQuery := WorldCounted (hs := HashSpec) (C := C) (Forwarded C)

/-- One call through either role costs one exactly on the class that the reduction forwards as an upper bound. -/
theorem streamCall_bound (b : Bool) (t : (RoleWorld (C := C)).Domain) (s : TableState C) :
    IsQueryBoundP (((byteWorld aes).streamCall b t).run s) (IsNetHash HashSpec)
      (if forwardedRoleQuery t then 1 else 0) := by
  rcases t with n | x | cell
  · rw [ite_eq_right (show ¬ forwardedRoleQuery (C := C) (.inl n) from id)]
    change IsQueryBoundP ((forwardCall (.inl n)).run s) _ 0
    simp only [forwardCall, StateT.run_lift, isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl id, fun _ => isQueryBoundP_pure _ _ _⟩
  · change IsQueryBoundP ((byteCall b (.inr x)).run s) _ (if Forwarded C x then 1 else 0)
    by_cases h : ∃ q : SetupQuery C, setupBytes q = x
    · rw [ite_eq_right (show ¬ Forwarded C x from fun hn => hn h)]
      obtain ⟨q, rfl⟩ := h
      exact byteCall_setup b q s
    · rw [ite_eq_left (show Forwarded C x from h)]
      simp only [byteCall, h, ite_false, forwardCall, StateT.run_lift, isQueryBoundP_query_bind_iff]
      exact ⟨Or.inr Nat.one_pos, fun _ => isQueryBoundP_pure _ _ _⟩
  · rw [ite_eq_right (show ¬ forwardedRoleQuery (C := C) (.inr (.inr cell)) from id)]
    have h := (streamCall_stream_cost (byteWorld (C := C) aes) b cell).cost_le s
    apply (isQueryBoundP_iff_cost_le _ _ _).2
    have eq : (fun t => ((if IsNetHash HashSpec t then 1 else 0 : ℕ) : ℕ∞)) =
        (fun t => (setupCharge t : ℕ∞)) := by funext t; cases t <;> simp [IsNetHash, setupCharge]
    simpa only [eq, Nat.cast_zero] using h

/-- Forward both roles to the same oracle after dropping their role labels. -/
abbrev eraseRoleQueries := QueryImpl.ofLift (RoleWorld (C := C)) (OracleComp (RoleWorld (C := C))) +
  QueryImpl.ofLift (RoleWorld (C := C)) (OracleComp (RoleWorld (C := C)))
/-- Interpret calls to the byte table using the role of the caller. -/
abbrev runRoleQueries := (byteWorld (C := C) aes).streamCall true + (byteWorld (C := C) aes).streamCall false

/-- The byte handler preserves the forwarded-call upper bound of the same program with public roles. -/
theorem roles_bound {α : Type} (oa : OracleComp (RoleSpec C) α) (n : ℕ)
    (h : IsQueryBoundP (simulateQ eraseRoleQueries oa) (forwardedRoleQuery (C := C)) n) (s : TableState C) :
    IsQueryBoundP ((simulateQ (runRoleQueries aes) oa).run s) (IsNetHash HashSpec) n := by
  induction oa using OracleComp.inductionOn generalizing n s with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at h ⊢
    rcases t with t | t
    all_goals
      simp only [eraseRoleQueries, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr, QueryImpl.ofLift_apply,
        isQueryBoundP_query_bind_iff] at h
      refine (isQueryBoundP_bind (streamCall_bound aes _ t s) (fun r _ => ih r.1 _ (h.2 r.1) r.2)).mono ?_
      by_cases ht : forwardedRoleQuery (C := C) t
      · have hn := h.1.resolve_left (not_not.mpr ht)
        simp only [ht, ite_true]
        omega
      · simp [ht]

/-- Every output through the table also occurs with the public roles. -/
theorem roles_support {α : Type} (oa : OracleComp (RoleSpec C) α) (s : TableState C)
    {z : α × TableState C} (hz : z ∈ support ((simulateQ (runRoleQueries aes) oa).run s)) :
    z.1 ∈ support (simulateQ eraseRoleQueries oa) := by
  have h := mem_support_of_mem_support_simulateQ_run _ _ _ hz
  generalize z.1 = a at h ⊢
  clear hz
  induction oa using OracleComp.inductionOn with
  | pure b => simpa using h
  | query_bind t k ih =>
    obtain ⟨u, hu, ha⟩ := (mem_support_bind_iff _ _ _).1 h
    simp only [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff]
    refine ⟨u, ?_, ih u ha⟩
    rcases t with t | t <;> exact hu

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount
