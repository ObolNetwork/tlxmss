module

public import ThresholdLeanXmssTest.Dkg.TablePaths
public import ThresholdLeanXmssDkg.Proofs.ReductionBudget.Reduction

/-!
# Paths in the external oracle of the reduction

Both lifts rename a query and preserve its reply and external hash charge.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount

open ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg EthLib.Cryptography
open EthLib.Cryptography.HashSig (HashSpec)
open OracleComp OracleSpec PFunctor.FreeM

attribute [local instance] Classical.propDecidable

variable {C : Committee} {α : Type}
def topCharge (t : (TopForgerSpec C).Domain) : ℕ := if IsTopForgerHash HashSpec C t then 1 else 0
private def mid (t : (ForgerSpec C).Domain) : ℕ := if Tsig.IsAdversaryHash HashSpec C t then 1 else 0

private theorem liftPath {ι κ β : Type} {hs : OracleSpec ι} {gs : OracleSpec κ} {c : ι → ℕ} {d : κ → ℕ}
    (impl : QueryImpl hs (OracleComp gs)) (h : ∀ t, ExactCalls d (impl t) (c t))
    (oa : OracleComp hs β) {P : β → ℕ → Prop} (ho : Tracks c oa P) : Tracks d (simulateQ impl oa) P := by
  refine (tracks_simulate impl h oa).weaken ?_
  rintro z k ⟨p,rfl,rfl⟩
  exact ho p

/-- A certificate for the table run applies to its actual renaming into the top forger. -/
theorem liftSetup_tracks (x : SetupM C α) (s : TableState C) {P : α × TableState C → ℕ → Prop}
    (h : Tracks byteCharge (x.run s) P) :
    Tracks topCharge ((liftTable (liftSetup x)).run s) P := by
  apply liftPath toTopForger (c := mid)
  · intro t
    rcases t with (t|t)|r <;> exact tracks_query _ (fun _ => rfl)
  apply liftPath toForger _ _ h
  intro t
  cases t <;> exact tracks_query _ (fun _ => rfl)

/-- The completed paths of this external oracle are inhabited, for every computation. -/
theorem topPath (x : OracleComp (TopForgerSpec C) α) : Nonempty (Path x) := by
  refine ⟨Path.ofHandler (fun t => ?_) x⟩
  rcases t with (n | x) | (r | r)
  · exact (0 : Fin (n + 1))
  · exact (0 : HashSig.HashOutput)
  · cases r <;> exact none
  · cases r <;> exact none

/-- Running a single query and returning a fixed value retains the outer table state. -/
theorem pureAfterQuery {ι κ σ τ α : Type} {x : OracleSpec ι} {y : OracleSpec κ}
    (impl : QueryImpl x (StateT σ (StateT τ (OracleComp y)))) (j : ι) (a : α) (st : σ) (s : τ) :
    (((simulateQ impl (liftM (x.query j) >>= fun _ => pure a)).run' st).run s) =
      (((impl j).run st).run s >>= fun v => pure (a,v.2)) := by
  simp only [simulateQ_bind,simulateQ_spec_query,simulateQ_pure,StateT.run'_eq,StateT.run_bind,
    StateT.run_pure,map_eq_bind_pure_comp,bind_assoc]
  rfl

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount
