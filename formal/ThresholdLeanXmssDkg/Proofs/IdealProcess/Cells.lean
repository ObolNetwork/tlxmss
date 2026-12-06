module

public import ThresholdLeanXmssDkg.Proofs.IdealProcess.Build

/-!
# Cells of a settled dealer tree

Each chain row, randomizer, commitment and root of a settled tree is settled. These values
determine the inputs to signing a bottom root.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

variable {C : Committee} {ι : Type} [DecidableEq ι] {hs : OracleSpec ι}
  [∀ t, SampleableType (hs.Range t)]

private theorem settled_ofFnInOrder_go {α : Type} {n : ℕ}
    (f : Fin n → OracleComp (unifSpec + StreamWorld hs C) α) {w : World hs C} :
    ∀ (k : ℕ) (acc : Array α) (h : acc.size + k = n) {v : Vector α n},
      Settled w (HashSig.ofFnInOrder.go n f k acc h) v →
        (∀ (j : ℕ) (hj : j < acc.size), v[j]'(by omega) = acc[j]) ∧
          ∀ j : Fin n, acc.size ≤ j.val → Settled w (f j) v[j]
  | 0, acc, h, v, hv => by
    rw [HashSig.ofFnInOrder.go] at hv
    have e := Settled.unique hv (Settled.of_pure _ _)
    subst e
    refine ⟨fun j hj => rfl, fun j hj => absurd j.isLt (by omega)⟩
  | k + 1, acc, h, v, hv => by
    rw [HashSig.ofFnInOrder.go] at hv
    obtain ⟨x, hx, hrest⟩ := hv.bind_inv
    obtain ⟨hacc, hcells⟩ := settled_ofFnInOrder_go f k (acc.push x)
      (by simp only [Array.size_push]; omega) hrest
    have hlast : v[acc.size]'(by omega) = x := by
      rw [hacc acc.size (by simp)]
      simp
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · rw [hacc j (by simp; omega)]
      simp [Array.getElem_push, hj]
    · rcases Nat.lt_or_ge acc.size j.val with hlt | hle
      · exact hcells j (by simp; omega)
      · have e : j = ⟨acc.size, by omega⟩ := Fin.ext (by simp only; omega)
        rw [e, show v[(⟨acc.size, by omega⟩ : Fin n)] = v[acc.size]'(by omega) from rfl, hlast]
        exact hx

/-- Each entry of a settled vector in order is a settled entry. -/
private theorem Settled.ofFnInOrder_inv {α : Type} {n : ℕ}
    {f : Fin n → OracleComp (unifSpec + StreamWorld hs C) α} {w : World hs C} {v : Vector α n}
    (h : Settled w (HashSig.ofFnInOrder n f) v) (j : Fin n) : Settled w (f j) v[j] :=
  (settled_ofFnInOrder_go f n _ (by simp) h).2 j (by simp)

variable (hash : Tsig.Hash C (OracleComp (unifSpec + StreamWorld hs C)))
  (publicParam : PublicParam) (seeds : C.Term → Seed)

/-- A settled dealer tree has settled chain rows, randomizer values, commitments and root. -/
theorem Settled.dealerTree_inv {tree : Tree} {w : World hs C} {gen : GenTree}
    (h : Settled w (dealerTree hash publicParam seeds tree) gen) :
    (∀ (k : Fin (2 ^ LAYER_HEIGHT)) (l : Fin V),
      Settled w (chainRowAt hash publicParam seeds (treeLayer tree) (treeKey tree k.val) l)
        gen.cpk[k][l]) ∧
    (∀ k : Fin (2 ^ LAYER_HEIGHT), ∃ ρ,
      Settled w (Tsig.F hash seeds (.randomizer (treeLayer tree) (treeKey tree k.val))) ρ ∧
        Settled w (commitmentAt hash publicParam (treeLayer tree) (treeKey tree k.val) ρ)
          gen.commitments[k]) ∧
    Settled w (Tsig.treeRoot hash publicParam (treeLayer tree) gen.ends (treeNode tree)) gen.root := by
  unfold dealerTree at h
  obtain ⟨cpk, hcpk, h⟩ := h.bind_inv
  obtain ⟨commitments, hcom, h⟩ := h.bind_inv
  obtain ⟨root, hroot, h⟩ := h.bind_inv
  have e := Settled.unique h (Settled.of_pure _ _)
  subst e
  refine ⟨fun k l => ?_, fun k => ?_, ?_⟩
  · exact Settled.ofFnInOrder_inv (Settled.ofFnInOrder_inv hcpk k) l
  · obtain ⟨ρ, hρ, hc⟩ := (Settled.ofFnInOrder_inv hcom k).bind_inv
    exact ⟨ρ, hρ, hc⟩
  · exact hroot

/-- A settled chain row has settled PRF values and chain steps. -/
theorem Settled.chainRowAt_inv {layer : Layer} {e : UInt32} {l : Fin V} {w : World hs C}
    {row : Digest × Digest × Digest}
    (h : Settled w (chainRowAt hash publicParam seeds layer e l) row) :
    ∃ f₀ f₁ f₂ y₁ y₂ y₃,
      Settled w (Tsig.F hash seeds (.chain layer e l ⟨0, by decide⟩)) f₀ ∧
      Settled w (Tsig.F hash seeds (.chain layer e l ⟨1, by decide⟩)) f₁ ∧
      Settled w (Tsig.F hash seeds (.chain layer e l ⟨2, by decide⟩)) f₂ ∧
      Settled w (chainStep hash.lanes publicParam layer e l ⟨0, by decide⟩ f₀) y₁ ∧
      Settled w (chainStep hash.lanes publicParam layer e l ⟨1, by decide⟩ y₁) y₂ ∧
      Settled w (chainStep hash.lanes publicParam layer e l ⟨2, by decide⟩ y₂) y₃ ∧
      row = (Tsig.xor y₁ f₁, Tsig.xor y₂ f₂, y₃) := by
  unfold chainRowAt at h
  obtain ⟨f₀, h₀, h⟩ := h.bind_inv
  obtain ⟨f₁, h₁, h⟩ := h.bind_inv
  obtain ⟨f₂, h₂, h⟩ := h.bind_inv
  obtain ⟨y₁, k₁, h⟩ := h.bind_inv
  obtain ⟨y₂, k₂, h⟩ := h.bind_inv
  obtain ⟨y₃, k₃, h⟩ := h.bind_inv
  exact ⟨f₀, f₁, f₂, y₁, y₂, y₃, h₀, h₁, h₂, k₁, k₂, k₃, Settled.unique h (Settled.of_pure _ _)⟩

/-- Following settled steps gives the settled chain value at the destination. -/
theorem Settled.chain_of_steps {layer : Layer} {e : UInt32} {l : Fin V} {w : World hs C}
    (y : ℕ → Digest)
    (steps : ∀ k : Fin (CHAIN_LENGTH - 1),
      Settled w (chainStep hash.lanes publicParam layer e l k (y k)) (y (k.val + 1))) :
    ∀ (start n : ℕ) (h : start + n < CHAIN_LENGTH),
      Settled w (chain hash.lanes publicParam layer e l start n h (y start)) (y (start + n))
  | start, 0, h => by
    unfold chain
    rw [Wots.chain]
    exact Settled.of_pure _ _
  | start, n + 1, h => by
    have ih := Settled.chain_of_steps y steps start n (by omega)
    unfold chain at ih ⊢
    rw [Wots.chain]
    exact ih.bind (steps ⟨start + n, by omega⟩)

/-- The randomizer search for the top key computes the base from the opened value and message
before testing the trials. -/
def topSearch (b : Fin (2 ^ LAYER_HEIGHT)) (msg : Array UInt64)
    (ρ : Digest) :
    OracleComp (unifSpec + StreamWorld hs C) (Option (Randomizer × Vector (Fin CHAIN_LENGTH) V)) := do
  let base := halfOf 0 (← hash.lanes (thInput publicParam (.rnd .top (topKey b)) (ρ.toArray ++ msg)))
  Internal.findCodeword hash.lanes publicParam .top (topKey b) msg base 0 MAX_RANDOMIZER_TRIALS

/-- The chain values from unmasking the opened entries at the chosen codeword in the held top
tree. -/
def topOpenAfter (top : GenTree) (b : Fin (2 ^ LAYER_HEIGHT)) :
    Option (Randomizer × Vector (Fin CHAIN_LENGTH) V) →
      OracleComp (unifSpec + StreamWorld hs C) (Option (Randomizer × Vector Digest V))
  | none => pure none
  | some (randomizer, x) => do
      let opened ← HashSig.ofFnInOrder V fun l => Tsig.F hash seeds (.chain .top (topKey b) l x[l])
      return some (randomizer, Vector.ofFn fun l => Tsig.unmask top.cpk[b][l] x[l] opened[l])

/-- The chain values obtained by advancing each one-time signing chain to the chosen codeword. -/
def otsOpenAfter (b : Fin (2 ^ LAYER_HEIGHT)) :
    Option (Randomizer × Vector (Fin CHAIN_LENGTH) V) →
      OracleComp (unifSpec + StreamWorld hs C) (Option (Randomizer × Vector Digest V))
  | none => pure none
  | some (randomizer, x) => do
      let starts ← chainStarts publicParam (Tsig.thresholdPrf hash seeds) .top (topKey b)
      let y ← HashSig.ofFnInOrder V fun i =>
        chain hash.lanes publicParam .top (topKey b) i 0 x[i] (by simp) starts[i]
      return some (randomizer, y)

/-- If the top key's randomizer value and commitment are settled, the commitment check passes.
Top signing then has the law of the randomizer search followed by opening the chain values. -/
theorem topLayerSign_lawEq_topSearch (top : GenTree) (b : Fin (2 ^ LAYER_HEIGHT)) (root : Digest)
    (ρ : Digest) :
    LawEq (fun w => Settled w (Tsig.F hash seeds (.randomizer .top (topKey b))) ρ ∧
        Settled w (commitmentAt hash publicParam .top (topKey b) ρ) top.commitments[b])
      (topLayerSign hash publicParam seeds top b root)
      (topSearch hash publicParam b root.toArray ρ >>= topOpenAfter hash seeds top b) := by
  unfold topLayerSign
  refine LawEq.trans (LawEq.bind_settled (fun w hw => hw.1) _) ?_
  refine LawEq.trans (LawEq.bind_settled (fun w hw => hw.2) _) ?_
  refine LawEq.of_eq ?_
  simp only [ne_eq, not_true_eq_false, ite_false, topSearch, bind_assoc]
  congr 1
  funext lanes
  congr 1
  funext found
  rcases found with _ | ⟨randomizer, x⟩ <;> rfl

/-- In each world in which the randomizer value `ρ` of top key `b` is settled, `otsSign` under
`thresholdPrf` is the randomizer search with `ρ` and then the chains to the found codeword. -/
theorem otsSign_lawEq_topSearch (b : Fin (2 ^ LAYER_HEIGHT)) (msg : Array UInt64) (ρ : Digest) :
    LawEq (fun w => Settled w (Tsig.F hash seeds (.randomizer .top (topKey b))) ρ)
      (otsSign hash.lanes publicParam (Tsig.thresholdPrf hash seeds) .top (topKey b) msg)
      (topSearch hash publicParam b msg ρ >>= otsOpenAfter hash publicParam seeds b) := by
  unfold otsSign Internal.otsSignTrials randomizerBase
  simp only [Tsig.thresholdPrf, bind_assoc]
  refine LawEq.trans (LawEq.bind_settled (fun w hw => hw) _) ?_
  refine LawEq.of_eq ?_
  simp only [topSearch, bind_assoc, pure_bind]
  congr 1
  funext lanes
  congr 1
  funext found
  rcases found with _ | ⟨randomizer, x⟩ <;> rfl

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing
