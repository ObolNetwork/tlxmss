module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SeedLaneMatch

/-!
# Proofs: the matches of a commitment on the traced run

Key generation caches the commitment of each key with its seed. The trace of a run agrees with
its cache. So the matches of a commitment on the traced run cost `q / 2^128`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LeanXmssStaged

open EthLib EthLib.Cryptography EthLib.Cryptography.Xmss

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.Hash.Keccak (Lanes4)
open EthLib.Cryptography.HashSig (HashInput HashOutput ofOutputLanes)

variable {publicParam : PublicParam} {seed : UInt32 → Digest}

/-! ## Key generation caches each commitment -/

section KeyGen

-- Unfolding the tree height would build the whole tree when a term is checked.
attribute [local irreducible] LAYER_HEIGHT

/-- A run of the random oracle only extends its cache. -/
theorem le_of_mem_support_randomOracle {β : Type} (oa : OracleComp XmssSecurity.HashSpec β)
    {cache : XmssSecurity.HashSpec.QueryCache} {z : β × XmssSecurity.HashSpec.QueryCache}
    (hz : z ∈ support ((simulateQ XmssSecurity.HashSpec.randomOracle oa).run cache)) :
    cache ≤ z.2 :=
  QueryImpl.le_snd_of_mem_support_run_simulateQ_withCaching _ oa hz

/-- Entries computed in order keep a relation that later calls cannot break. -/
theorem mem_support_ofFnInOrder_rel {β : Type} : ∀ (k : ℕ) (f : Fin k → OracleComp
    XmssSecurity.HashSpec β)
    (R : Fin k → β → XmssSecurity.HashSpec.QueryCache → Prop),
    (∀ i b c c', R i b c → c ≤ c' → R i b c') →
    (∀ i c z, z ∈ support ((simulateQ XmssSecurity.HashSpec.randomOracle (f i)).run c) →
      R i z.1 z.2) →
    ∀ c z, z ∈ support ((simulateQ XmssSecurity.HashSpec.randomOracle
      (HashSig.ofFnInOrder k f)).run c) → ∀ i, R i z.1[i] z.2
  | 0, _, _, _, _, _, _, _, i => i.elim0
  | k + 1, f, R, hmono, hf, c, z, hz, i => by
      rw [HashSig.ofFnInOrder_succ] at hz
      simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
        mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨⟨head, c₁⟩, hhead, ⟨tail, c₂⟩, htail, rfl⟩ := hz
      have hrest := mem_support_ofFnInOrder_rel k (fun j => f j.succ) (fun j => R j.succ)
        (fun j => hmono j.succ) (fun j => hf j.succ) c₁ (tail, c₂) htail
      cases i using Fin.cases with
      | zero =>
          refine hmono 0 _ _ _ ?_ (show c₁ ≤ c₂ from le_of_mem_support_randomOracle _ htail)
          simpa using hf 0 c _ hhead
      | succ j => simpa [Vector.getElem_cast, Vector.getElem_append] using hrest j

/-- A commitment caches its input with the answer whose first half it returns. -/
theorem mem_support_commitment (publicParam : PublicParam) (e : UInt32) (s : Digest)
    (cache : XmssSecurity.HashSpec.QueryCache) (z : Digest × XmssSecurity.HashSpec.QueryCache)
    (hz : z ∈ support ((simulateQ XmssSecurity.HashSpec.randomOracle
      (commitment Unforgeability.H publicParam e s)).run cache)) :
    ∃ o, z.2 (commitmentInput publicParam e s) = some o ∧ z.1 = halfOf 0 (ofOutputLanes o) := by
  rw [commitment_eq] at hz
  simp only [simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hz
  obtain ⟨⟨o, c'⟩, ho, rfl⟩ := hz
  refine ⟨o, ?_, rfl⟩
  simp only [HashSig.oracleHash, HasQuery.query, simulateQ_spec_query] at ho
  have hcache := QueryImpl.withCaching_run_eq_cacheQuery uniformSampleImpl ho
  dsimp only at hcache ⊢
  rw [hcache]
  exact QueryCache.cacheQuery_self _ _ _

/-- Key generation has `P` of the key, keeps the key, and caches each commitment input with the
answer whose first half is the public commitment. -/
theorem mem_support_keyGenFromIdeal (key : IdealKey) (cache : XmssSecurity.HashSpec.QueryCache)
    (z : (PublicKeyA × StateA) × XmssSecurity.HashSpec.QueryCache)
    (hz : z ∈ support ((simulateQ XmssSecurity.HashSpec.randomOracle
      (keyGenFromIdeal Unforgeability.H key)).run cache)) :
    z.1.1.publicKey.publicParam = key.publicParam ∧ z.1.2.key = key ∧
      ∀ e : UInt32, ∃ o, z.2 (commitmentInput key.publicParam e (key.seed .bottom e)) = some o ∧
        z.1.1.commitments[e.toNat]? = some (halfOf 0 (ofOutputLanes o)) := by
  simp only [keyGenFromIdeal, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨⟨⟨publicKey, secretKey⟩, c₁⟩, hkeys, ⟨ends, c₂⟩, -, ⟨commitments, c₃⟩, hcommit, rfl⟩ := hz
  have hparam : publicKey.publicParam = key.publicParam := by
    simp only [Internal.keyGenFrom, publicParamOf, IdealKey.prf, simulateQ_bind, simulateQ_pure,
      StateT.run_bind, StateT.run_pure, pure_bind, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hkeys
    obtain ⟨x, -, h⟩ := hkeys
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨rfl, -⟩, -⟩ := h
    rfl
  refine ⟨hparam, rfl, fun e => ?_⟩
  have hrel := mem_support_ofFnInOrder_rel UInt32.size _
    (fun i d c => ∃ o, c (commitmentInput publicKey.publicParam (UInt32.ofNat i.val)
      (key.seed .bottom (UInt32.ofNat i.val))) = some o ∧ d = halfOf 0 (ofOutputLanes o))
    (fun i d c c' ⟨o, ho, hd⟩ hle => ⟨o, hle ho, hd⟩)
    (fun i c z hz => mem_support_commitment _ _ _ c z hz) c₂ (commitments, c₃) hcommit
    ⟨e.toNat, e.toNat_lt_size⟩
  obtain ⟨o, ho, hd⟩ := hrel
  refine ⟨o, ?_, ?_⟩
  · have he : UInt32.ofNat e.toNat = e := UInt32.ofNat_toNat
    rw [he] at ho
    rwa [hparam] at ho
  · exact (Vector.getElem?_eq_getElem e.toNat_lt_size).trans (congrArg some hd)

end KeyGen

section Run

-- Unfolding the tree height would build the whole tree when a term is checked.
attribute [local irreducible] LAYER_HEIGHT

/-! ## The trace agrees with the cache -/

/-- A lifted computation of the hash oracle runs in the random oracle model as in the random
oracle. -/
theorem run_romImpl_liftM {β : Type} (oa : OracleComp XmssSecurity.HashSpec β)
    (cache : XmssSecurity.HashSpec.QueryCache) :
    (simulateQ XmssSecurity.HashSpec.romImpl
      (liftM oa : OracleComp (unifSpec + XmssSecurity.HashSpec) β)).run cache =
      (simulateQ XmssSecurity.HashSpec.randomOracle oa).run cache := by
  rw [← liftComp_eq_liftM, QueryImpl.simulateQ_add_liftComp_right]

/-- A run of the random oracle model only extends its cache. -/
theorem le_of_mem_support_romImpl {β : Type} (oa : OracleComp (unifSpec + XmssSecurity.HashSpec) β)
    {cache : XmssSecurity.HashSpec.QueryCache} {z : β × XmssSecurity.HashSpec.QueryCache}
    (hz : z ∈ support ((simulateQ XmssSecurity.HashSpec.romImpl oa).run cache)) : cache ≤ z.2 :=
  OracleComp.le_snd_of_mem_support_run_unifFwdImpl_add_withCaching _ oa hz

/-! ## The calls of the traced run -/

/-- The facts of key generation that a match of a commitment needs. -/
def KeyGenFacts (key : IdealKey) (z : (PublicKeyA × StateA) × XmssSecurity.HashSpec.QueryCache) :
    Prop :=
  z.1.1.publicKey.publicParam = key.publicParam ∧ z.1.2.key = key ∧
    ∀ e : UInt32, ∃ o, z.2 (commitmentInput key.publicParam e (key.seed .bottom e)) = some o ∧
      z.1.1.commitments[e.toNat]? = some (halfOf 0 (ofOutputLanes o))

end Run

end LeanXmssStaged
