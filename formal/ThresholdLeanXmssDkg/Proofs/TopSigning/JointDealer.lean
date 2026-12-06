module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Rounds.SearchReplay
public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.RealUnread

/-!
# The dealer and the pads at a fixed hash table

The bottom tree, its opening and the one chain position used by its top signature are functions of
the dealer and the hash table.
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

/-- **The fixed byte table** supplies a deterministic answer to every hash query. -/
abbrev Table := QueryImpl HashSpec Id
/-- The index of a top signing key and its bottom tree. -/
abbrev Key := Fin (2 ^ LAYER_HEIGHT)
/-- A table of mask values indexed by top key and chain. -/
abbrev RowDraw := Key × Fin V → BitVec 128
/-- A spare value for each top key whose bottom tree fails. -/
abbrev SpareDraw := Key → BitVec 128
/-- **Fixed-table evaluation** answers hash queries from the table and forwards coin queries. -/
abbrev Fixed (f : Table) {α : Type} (o : OracleComp (unifSpec + HashSpec) α) :=
  simulateQ (unifFwdAnswerImpl f) o

variable {C : Committee} (f : Table) (d : Tsig.Dealer C)

/-- The result of building key `b` at the table. -/
def tree (b : Key) : Option Tsig.BottomTree :=
  (Tsig.bottomTree (Tsig.tableHash C f) d.publicParam d.seeds d.top b).run

/-- The round-1 opening for key `b`. -/
def opening (b : Key) : Digest :=
  (Tsig.F (Tsig.tableHash C f) d.seeds (.randomizer .top (topKey b))).run

/-- The saved answer to a tree request. -/
def bottom (b : Key) : Option (Tsig.BottomTree × Digest) :=
  (tree f d b).map fun t => (t, opening f d b)

/-- The tree published by the forger given its three draws. -/
def publicTop (a z : RowDraw) (s : SpareDraw) : GenTree :=
  let h := Tsig.tableHash C f
  let ρ := fun b => ((bottom f d b).map Prod.snd).getD (Tsig.lanes2 (s b))
  ⟨Vector.ofFn fun b => Vector.ofFn fun l =>
    (Tsig.lanes2 (a (b, l)), Tsig.lanes2 (z (b, l)), d.top.chainEnds[b][l]),
    Vector.ofFn fun b => (commitmentAt h d.publicParam .top (topKey b) (ρ b)).run, d.top.root⟩

/-- The fixed table evaluates the commitment to its deterministic value. -/
private theorem fixed_commitment (p : PublicParam) (e : UInt32) (ρ : Digest) :
    Fixed f (commitmentAt (Tsig.romHash C) p .top e ρ) =
      pure (commitmentAt (Tsig.tableHash C f) p .top e ρ).run := by
  rw [Fixed, commitmentAt_map_monad _ (Tsig.tableSim_pure f) (Tsig.tableSim_bind f),
    Tsig.mapHash_romHash, ← commitmentAt_map_monad Tsig.idProb Tsig.idProb_pure Tsig.idProb_bind]

/-- The hash table fixes the randomizer opening for each top key. -/
theorem fixed_F (b : Key) :
    Fixed f (Tsig.F (Tsig.romHash C) d.seeds (.randomizer .top (topKey b))) = pure (opening f d b) := by
  rw [Fixed, F_map_monad _ (Tsig.tableSim_pure f) (Tsig.tableSim_bind f), Tsig.mapHash_romHash,
    ← F_map_monad Tsig.idProb Tsig.idProb_pure Tsig.idProb_bind]
  rfl

/-- Only cached trees which coincide with building the tree may be reused. -/
def Stored (st : Tsig.SignerState C) : Prop :=
  st.dealer = d ∧ ∀ b v, st.trees b = some v → v = tree f d b

/-- Cache the bottom tree result at its key, including a failed build. -/
def remember (st : Tsig.SignerState C) (b : Key) : Tsig.SignerState C :=
  { st with trees := Function.update st.trees b (some (tree f d b)) }

/-- Recording an answer preserves every cached tree. -/
theorem stored_remember {st : Tsig.SignerState C} (hs : Stored f d st) (b : Key) :
    Stored f d (remember f d st b) := by
  refine ⟨hs.1, fun k v hv => ?_⟩
  by_cases h : k = b
  · subst k
    simpa [remember] using hv.symm
  · exact hs.2 k v (by simpa [remember, h] using hv)

/-- Reading a tree caches its deterministic answer, including a failed build. -/
theorem fixed_bottomOnce (st : Tsig.SignerState C) (hs : Stored f d st) (b : Key) :
    Fixed f (Tsig.bottomOnce (Tsig.romHash C) st b) = pure (tree f d b, remember f d st b) := by
  rw [Fixed, bottomOnce_map_monad _ (Tsig.tableSim_pure f) (Tsig.tableSim_bind f), Tsig.mapHash_romHash,
    ← bottomOnce_map_monad Tsig.idProb Tsig.idProb_pure Tsig.idProb_bind]
  unfold Tsig.idProb Tsig.bottomOnce
  cases hv : st.trees b with
  | some v =>
    rw [← hs.2 b v hv]
    congr 1
    simp [remember, ← hs.2 b v hv, ← hv, Function.update_eq_self]
  | none =>
    simp only [Id.run_bind, Id.run_pure, hs.1, tree, remember]

/-- The fixed table interprets an ordinary signing-operator call deterministically. -/
theorem fixed_answer (st : Tsig.SignerState C) (q : Tsig.Request C) :
    Fixed f (Tsig.answer (Tsig.romHash C) st q) =
      pure (Tsig.answer (Tsig.tableHash C f) st q).run := by
  rw [Fixed, answer_map_monad _ (Tsig.tableSim_pure f) (Tsig.tableSim_bind f), Tsig.mapHash_romHash,
    ← answer_map_monad Tsig.idProb Tsig.idProb_pure Tsig.idProb_bind]

/-- At a fixed table the operator gives the saved answer and records the tree. -/
theorem fixed_tree (st : Tsig.SignerState C) (hs : Stored f d st) (b : Key) :
    Fixed f (Tsig.answer (Tsig.romHash C) st (.tree b)) = pure (bottom f d b, remember f d st b) := by
  unfold Tsig.answer
  simp only [Fixed, simulateQ_bind, fixed_bottomOnce f d st hs, pure_bind]
  cases ht : tree f d b with
  | none => simp [bottom, ht]; rfl
  | some t =>
    simp only [simulateQ_bind, simulateQ_pure, remember, hs.1]
    change (Fixed f (Tsig.F (Tsig.romHash C) d.seeds (.randomizer .top (topKey b))) >>=
      fun ρ => pure ((some (t, ρ) : Option (Tsig.BottomTree × Digest)), _)) = _
    rw [fixed_F f d b, pure_bind]
    simp only [bottom, ht, Option.map_some]

/-- A forger top tree with the saved answers evaluates to `publicTop`. -/
theorem fixed_forgerTop (a z : RowDraw) (s : SpareDraw) :
    Fixed f (forgerTop (Tsig.romHash C) d.publicParam d.top a z fun b =>
      match bottom f d b with
      | some v => v.2
      | none => Tsig.lanes2 (s b)) = pure (publicTop f d a z s) := by
  simp only [Fixed, forgerTop, simulateQ_bind, simulateQ_pure,
    HashSig.ofFnInOrder_map_monad _ (Tsig.tableSim_pure f) (Tsig.tableSim_bind f), fixed_commitment]
  rw [← HashSig.ofFnInOrder_map_monad Tsig.idProb Tsig.idProb_pure Tsig.idProb_bind]
  simp only [Tsig.idProb, pure_bind, HashSig.ofFnInOrder_run, publicTop]
  congr 2
  congr 1
  funext b
  cases bottom f d b <;> rfl

private theorem spare_value (t : Option Tsig.BottomTree) (ρ spare : Digest) :
    (if t.isNone then spare else ρ) = (match t.map (fun v => (v, ρ)) with
      | some p => p.2 | none => spare) := by
  cases t <;> rfl

/-- All three draws of `spareTop` give the forger top tree. -/
theorem fixed_spareTop :
    Fixed f (spareTop (Tsig.romHash C) true d) = (do
      let a ← $ᵗ RowDraw
      let z ← $ᵗ RowDraw
      let s ← $ᵗ SpareDraw
      pure (publicTop f d a z s)) := by
  simp only [Fixed, spareTop, simulateQ_bind, Tsig.simulateQ_table_liftM_prob,
    simulateQ_spareLoop, pure_bind]
  refine bind_congr fun a => bind_congr fun z => bind_congr fun s => ?_
  rw [← fixed_forgerTop f d a z s]
  congr 2
  funext b
  simp only [spareOpened, spareStep, Id.run_bind, Id.run_pure,
    Bool.true_and, bottom, tree, opening]
  simpa [tree, opening] using spare_value (tree f d b) (opening f d b) (Tsig.lanes2 (s b))

end ThresholdLeanXmss.Dkg.TreeGeneration.JointDistribution
