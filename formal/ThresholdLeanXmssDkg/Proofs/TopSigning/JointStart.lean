module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.JointRun

/-!
# Moving the coalition and tree requests to the start

The initial corruption gives the dealer's coalition keys.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.JointDistribution

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec
open ThresholdLeanXmss.Reduction.MapMonad

attribute [local instance] Classical.propDecidable
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} (f : Table) (d : Tsig.Dealer C)

variable (D : Coalition C)

/-- Request the keys of each operator in the coalition. -/
def corruptQueries : ReductionM HashSpec C (C.Party → Option (Tsig.Keys C)) := do
  let keys ← C.parties.mapM fun i => if i ∈ D.1 then operatorQuery (.corrupt i) else pure none
  pure fun i => keys.getD i.val none

/-- The signing oracle answers the reduction's corruption queries as a single coalition
corruption. -/
theorem outer_corrupt :
    simulateQ (outer C) (corruptQueries D) = corruptCoalition (Tsig.romHash C) D := by
  unfold corruptQueries corruptCoalition
  rw [simulateQ_bind, mapM_map_monad (fun o => simulateQ (outer C) o)
    (fun a => simulateQ_pure _ a) (fun x k => simulateQ_bind _ x k)]
  congr 1
  congr 1
  funext i
  by_cases h : i ∈ D.1 <;> simp [h]
  exact outer_query (.corrupt i)

/-- The reduction's request for a bottom tree and its randomizer opening. -/
def askTree (b : Key) : ReductionM HashSpec C (Option (Tsig.BottomTree × Digest)) := operatorQuery (.tree b)

/-- The signing oracle's answer to a bottom tree request. -/
def treeGame (b : Key) : Game C (Option (Tsig.BottomTree × Digest)) :=
  Tsig.operatorOracle (Tsig.scheme C (Tsig.romHash C)) (.tree b)

/-- Request the bottom trees in list order. -/
def treeQueries (bs : List Key) : Game C (List (Option (Tsig.BottomTree × Digest))) :=
  bs.mapM (treeGame (C := C))

/-- The signing oracle answers each forwarded tree request in list order. -/
theorem outer_trees (bs : List Key) :
    simulateQ (outer C) (bs.mapM (askTree (C := C))) = treeQueries (C := C) bs := by
  rw [mapM_map_monad (fun o => simulateQ (outer C) o)
    (fun a => simulateQ_pure _ a) (fun x k => simulateQ_bind _ x k) _ bs]
  exact congrArg (fun g => bs.mapM g) (funext fun b => outer_query (C := C) (.tree b))

/-- The operator state after caching each requested tree result. -/
def afterTrees (bs : List Key) (s : Tsig.SignerState C) :=
  bs.foldl (remember f d) s

/-- The requests and fixed-table answers for a list of bottom trees. -/
def treeLog (bs : List Key) : Log C :=
  bs.map fun b => ⟨Tsig.Request.tree b, bottom f d b⟩

/-- Caching the requested trees preserves agreement with a state that stores correct results. -/
theorem afterTrees_agree (bs : List Key) (s : Tsig.SignerState C) (hs : Stored f d s) :
    Agree f d s (afterTrees f d bs s) := by
  induction bs generalizing s with
  | nil => exact ⟨hs, hs, rfl, rfl⟩
  | cons b bs ih =>
    have h := ih (remember f d s b) (stored_remember f d hs b)
    exact ⟨hs, h.right, h.corrupt, h.bound⟩

/-- Tree requests release no operator. -/
theorem releases_treeLog (bs : List Key) : releases (treeLog f d bs) = [] := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp [releases, treeLog, Signing.IsTreeEntry]

/-- The deterministic answers, operator state and full tree log after any list
of tree requests, including repeated requests. -/
theorem fixed_trees (bs : List Key) (s : Tsig.SignerState C) (hs : Stored f d s) :
    Fixed f (((treeQueries (C := C) bs).run s).run) =
      pure ((bs.map (bottom f d), afterTrees f d bs s), treeLog f d bs) := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    have one : Fixed f (((treeGame (C := C) b).run s).run) =
        pure ((bottom f d b, remember f d s b), treeLog f d [b]) := by
      change Fixed f (((Tsig.operatorOracle (Tsig.scheme C (Tsig.romHash C)) (.tree b)).run s).run) = _
      simp only [Fixed, Tsig.operatorOracle, Tsig.scheme, StateT.run_mk, WriterT.run_mk,
        simulateQ_map, fixed_tree f d s hs b]
      rfl
    rw [treeQueries, List.mapM_cons]
    change Fixed f ((((treeGame (C := C) b >>= fun a =>
        treeQueries bs >>= fun l => pure (a :: l)).run s).run)) = _
    simp only [Fixed, StateT.run_bind, WriterT.run_bind', simulateQ_bind, simulateQ_map,
      one, pure_bind, ih (remember f d s b) (stored_remember f d hs b), map_pure,
      StateT.run_pure, WriterT.run_pure', simulateQ_pure]
    simp [Prod.map, treeLog, afterTrees]

/-- Indexing the eager list at key `b` returns the saved answer for `b`. -/
theorem saved_lookup {α : Type} (v : Key → Option α) :
    (fun b : Key => ((List.finRange (2 ^ LAYER_HEIGHT)).map v).getD b.val none) = v := by
  funext b
  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by simp only [List.length_finRange]; exact b.isLt)]
  simp

end ThresholdLeanXmss.Dkg.TreeGeneration.JointDistribution
