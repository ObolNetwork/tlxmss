module

public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.Scan.SignStep

/-!
# Proofs: the staged signer of the model, with the search at the binding of the message

In this model, the binding of a message draws a uniform base `R_0`, runs the search and keeps the
result. Each later request replays the kept result, and the binding has the selection bound of
`Ghost.sign_select_le`. The replies of this model differ from those of `answerA`, and
`Proofs/Unforgeability/Staged/Handlers.lean` has the matched handlers.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace LeanXmssStaged

open XmssSecurity (ChainIndex Concrete.bottomRootNode Concrete.precomputedCappedSign
    Concrete.precomputedSignBoundedAttempts Concrete.signingRandomness
    Concrete.signingRandomness_eq Concrete.topPart Concrete.topSignedAt Digest Encoding
    Ghost.scanStatus_eq Ghost.scan_landing_eq HashSpec LayerSignature LeafIndex Message
    OracleWorld Partner.IsHit Partner.W Partner.isHit_iff Randomness Scan.scanStatus
    Scan.selection_uniform_eq SecretKey Signature TopIndex chainLength digestBits lifetime romImpl
    signingAttemptLimit topLifetime treeHeight)

/-- A request to the staged signer of the model. -/
inductive ModelRequest
  | tree (key : TopIndex)
  | opening (leafIndex : LeafIndex) (message : Message)
  | find (leafIndex : LeafIndex) (message : Message)
  | sign (leafIndex : LeafIndex) (message : Message)

/-- The public data of a bottom tree in the model.

These are the chain ends of its keys, its root and the top signature of the root. -/
structure ModelTreeData where
  chainEnds : Fin topLifetime → ChainIndex → Digest
  root : Digest
  topSignature : LayerSignature

/-- An answer of the staged signer of the model. -/
inductive ModelAnswer
  | tree (data : ModelTreeData)
  | opening (base : Randomness)
  | found (randomness : Randomness)
  | signature (signature : Signature)

/-- What the binding of a leaf index keeps: the message, the base and the result of the search. -/
structure Binding where
  message : Message
  base : Randomness
  result : Option Signature

/-- The binding: a uniform base, then at most `A_max` trials, as the one-step signer does. -/
noncomputable def bindLeaf (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message) :
    OracleComp OracleWorld Binding := do
  let base ← liftM Concrete.signingRandomness
  let result ← Concrete.precomputedSignBoundedAttempts secretKey leafIndex message base
    signingAttemptLimit 0
  return ⟨message, base, result⟩

/-- Key `k` of bottom tree `key`. -/
def leafOfTreeKey (key : TopIndex) (k : Fin topLifetime) : LeafIndex :=
  ⟨topLifetime * key.val + k.val, by
    have hkey := key.isLt
    have hk := k.isLt
    simp only [lifetime, topLifetime, treeHeight, Nat.reducePow, Nat.reduceMul] at hkey hk ⊢
    omega⟩

-- `opening` returns the base, so the adversary can compute every trial digest after it.
-- `find` and `sign` replay the kept result, with no oracle call and no change of state.

/-! ## The binding is the one-step signer -/

/-- The binding selects a cached hit `y` with probability at most `W y / 2^128`.

It is the bound of the one-step signer, `Ghost.sign_select_le`, at the binding request. -/
theorem bindLeaf_select_le (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message)
    (cache : QueryCache HashSpec) (ρ : Randomness)
    (hy : Partner.IsHit cache secretKey.parameter leafIndex (message, ρ)) :
    Pr{let r ← (simulateQ romImpl (bindLeaf secretKey leafIndex message)).run cache}[
        ∃ s, r.1.result = some s ∧ s.randomness = ρ] ≤
      Partner.W cache secretKey.parameter leafIndex (message, ρ) *
        ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ := by
  have hsample :
      (simulateQ romImpl (liftM Concrete.signingRandomness)).run cache =
        (fun base => (base, cache)) <$> Concrete.signingRandomness := by
    change (simulateQ (unifFwdImpl HashSpec +
        (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp)))
      (liftM Concrete.signingRandomness)).run cache = _
    exact roSim.run_liftM (hashSpec := HashSpec)
      (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp))
      Concrete.signingRandomness cache
  have hstatus : Scan.scanStatus secretKey leafIndex message cache ρ = .hit := by
    rw [Ghost.scanStatus_eq]; exact (Partner.isHit_iff (message, ρ)).mp hy
  rw [bindLeaf, simulateQ_bind, StateT.run_bind, hsample, Concrete.signingRandomness_eq,
    bind_map_left]
  refine le_trans (le_of_eq ?_)
    ((Scan.selection_uniform_eq secretKey leafIndex message cache ρ hstatus).le.trans (le_of_eq ?_))
  · rw [OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_bind_eq_tsum]
    refine tsum_congr fun base => congrArg (_ * ·) ?_
    rw [simulateQ_bind, StateT.run_bind]
    simp only [simulateQ_pure, StateT.run_pure]
    rw [bind_pure_comp, prEvent_map]
  · rw [Ghost.scanStatus_eq, Partner.W, ← Ghost.scan_landing_eq]
    congr 1

end LeanXmssStaged
