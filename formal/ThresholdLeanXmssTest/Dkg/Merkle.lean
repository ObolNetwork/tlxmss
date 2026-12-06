module

public import ThresholdLeanXmssTest.Dkg.Paths
public import ThresholdLeanXmssDkg.Proofs.ReductionBudget.Program

/-!
# The exact PRF, root and vote charges

The address of every leaf and internal node lies outside the setup domain.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount

open ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.Hash.Keccak (lanesBytes)
open OracleComp OracleSpec PFunctor.FreeM

attribute [local instance] Classical.propDecidable
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {ι α : Type} {hs : OracleSpec ι}
variable (aes : Aes) (D : Coalition C)

/-- Hash charge in the stream world of the simulated ceremony. -/
def worldCharge (C : Committee) (t : (unifSpec + StreamWorld HashSpec C).Domain) : ℕ :=
  if WorldCounted (hs := HashSpec) (Forwarded C) t then 1 else 0

/-- The public instruction forwards its lane input exactly when the encoding lies outside setup. -/
def laneCharge (C : Committee) (x : Array UInt64) : ℕ := if Forwarded C (lanesBytes x) then 1 else 0

abbrev MerkleQueries.H := hiddenHash (romHash C aes) D

open MerkleQueries (H)

theorem lanes_exact (x : Array UInt64) : ExactCalls (worldCharge C) ((H aes D).lanes x) (laneCharge C x) := by
  change ExactCalls _ (Dkg.liftStreams ((romHash C aes).lanes x)) _
  rw [romHash_lanes_eq]
  rintro ⟨_,_⟩
  change worldCharge C (.inr (.inl (lanesBytes x))) + 0 = laneCharge C x
  by_cases h : Forwarded C (lanesBytes x) <;> simp [worldCharge, laneCharge, WorldCounted, h]

theorem prf_exact (seed : Seed) (x : Tsig.Point) :
    ExactCalls (worldCharge C) ((H aes D).prf seed x) 1 := by
  change ExactCalls _ (Dkg.liftStreams ((romHash C aes).prf seed x)) _
  rw [romHash_prf_eq]
  rintro ⟨_,_⟩
  change worldCharge C (.inr (.inl (EthLib.Base.listEquivByteArray.symm (Tsig.prfInput seed x)))) + 0 = 1
  rw [Nat.add_zero]
  unfold worldCharge
  apply ite_eq_left
  exact fun ⟨q,hq⟩ => prfInput_ne_setupBytes seed x q hq.symm

theorem F_exact (seeds : C.Term → Seed) (x : Tsig.Point) :
    ExactCalls (worldCharge C) (Tsig.F (H aes D).toHash seeds x) C.terms.length := by
  unfold Tsig.F
  refine ExactCalls.bind (m := 0) ?_ (fun _ => tracks_pure _ rfl)
  simpa using exactCalls_mapM (fun t => (H aes D).prf (seeds t) x) (fun _ => 1)
    (fun t => prf_exact aes D (seeds t) x) C.terms

private theorem thLane (p : PublicParam) (a : Address) (v : Array UInt64) :
    laneCharge C (thInput p a v) = 1 := by
  unfold laneCharge
  apply ite_eq_left
  exact fun ⟨q,hq⟩ => lanesBytes_thInput_ne_setupBytes p a v q hq.symm

private theorem th_exact {c : ι → ℕ} (H : Tsig.Hash C (OracleComp hs))
    (h : ∀ p a v, ExactCalls c (H.lanes (thInput p a v)) 1) (p : PublicParam) (a : Address)
    (v : Array UInt64) : ExactCalls c (th H.lanes p a v) 1 := by
  unfold th
  exact (h p a v).bind (m := 0) fun _ => tracks_pure _ rfl

private theorem node_exact {c : ι → ℕ}
    (node : Merkle.Position → α → α → OracleComp hs α) (leaf : ℕ → OracleComp hs α)
    (hn : ∀ p a b, ExactCalls c (node p a b) 1) (hl : ∀ j, ExactCalls c (leaf j) 1) :
    ∀ h j, ExactCalls c (Merkle.node.go node leaf h j) (2 * 2 ^ h - 1)
  | 0, j => hl j
  | h+1, j => by
    let n := 2 * 2 ^ h - 1
    have eq : 2 * 2 ^ (h + 1) - 1 = n + (n + 1) := by
      have := Nat.two_pow_pos h
      simp only [n, pow_succ]
      omega
    rw [eq]
    exact (node_exact node leaf hn hl h (2*j)).bind fun a =>
      (node_exact node leaf hn hl h (2*j+1)).bind fun b => hn _ a b

/-- The public part of tree generation charges every leaf and every internal node once. -/
theorem root_exact (p : PublicParam) (l : Layer) (ends : ℕ → Vector Digest V) (j : ℕ) :
    ExactCalls (worldCharge C) (simulateQ (publicImpl (H aes D).toHash)
      (Tsig.treeRoot (publicHash (C := C)) p l ends j)) (2 * 2 ^ LAYER_HEIGHT - 1) := by
  apply ExactCalls.simulate (c := laneCharge C) _ _ (lanes_exact aes D)
  have h (p : PublicParam) (a : Address) (v : Array UInt64) :
      ExactCalls (laneCharge C) ((publicHash (C := C)).lanes (thInput p a v)) 1 := by
    exact tracks_query _ (fun _ => thLane _ _ _)
  apply node_exact
  · intro pos a b
    exact th_exact _ h _ _ _
  · intro pos
    exact th_exact _ h _ _ _

/-- Tabulating a vector uses one charged call per index when each entry costs one. -/
theorem vector_exact {c : ι → ℕ} (n : ℕ) (f : Fin n → OracleComp hs α)
    (h : ∀ i, ExactCalls c (f i) 1) : ExactCalls c (ofFnInOrder n f) n := by
  suffices go : ∀ (k : ℕ) (acc : Array α) (he : acc.size + k = n),
      ExactCalls c (HashSig.ofFnInOrder.go n f k acc he) k from go _ _ _
  intro k
  induction k with
  | zero => exact fun acc _ => tracks_pure _ rfl
  | succ k ih =>
    intro acc he
    simp only [HashSig.ofFnInOrder.go]
    simpa only [Nat.one_add] using (h ⟨acc.size, by omega⟩).bind (fun a => ih (acc.push a) (by simp; omega))

/-- The vote on a top tree charges every leaf, even when that tree's root was just evaluated. -/
theorem topVote_exact (p : PublicParam) (g : GenTree) :
    ExactCalls (worldCharge C) (genVote (H aes D) p .top g) (2 ^ LAYER_HEIGHT) := by
  unfold genVote topLeaves
  refine (show ExactCalls _ _ (2 ^ LAYER_HEIGHT + 0) from ExactCalls.bind ?_ fun x => ?_)
  · apply vector_exact
    intro i
    apply th_exact _ _ _ _ _
    intro p a v
    rw [← thLane (C := C) p a v]
    exact lanes_exact _ _ _
  · exact exact_zero_of_bound _ ((hashCost aes D).voteTop x g.root)

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount
