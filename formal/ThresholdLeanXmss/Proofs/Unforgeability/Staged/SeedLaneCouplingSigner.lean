module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SeedLaneCouplingSim
public import EthLib.Cryptography.Proofs.Xmss.MapMonad
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SeedLaneMatchRun

/-!
# Proofs: the signer of the simulator reads no seed

Two facts about the eager signer, for any hash.

- A map of monads that keeps `pure` and `bind` sends the signer over `H` to the signer over the
  image of `H`. So a simulated signer is the signer over the simulated hash.
- With a hash whose derivations ignore the seeds, the signer of another key with the same
  derivations gives the same run. Only the seeds in the answers of `opening` and `tree` change.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LeanXmssStaged

open EthLib EthLib.Cryptography EthLib.Cryptography.Xmss

open OracleComp OracleSpec
open EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.Hash.Keccak (Lanes4)

-- Unfolding the tree height would build the whole tree when a term is checked.
attribute [local irreducible] LAYER_HEIGHT

/-! ## Maps of monads -/

section Map

variable {m m' : Type → Type} [Monad m] [Monad m'] [LawfulMonad m] [LawfulMonad m']
  (φ : ∀ {β : Type}, m β → m' β)
  (map_pure : ∀ {β : Type} (b : β), φ (pure b) = pure b)
  (map_bind : ∀ {β γ : Type} (x : m β) (f : β → m γ), φ (x >>= f) = φ x >>= fun b => φ (f b))
  (H : Array UInt64 → m Lanes4)

include map_pure map_bind

omit [LawfulMonad m] [LawfulMonad m'] map_bind in
theorem prf_map_monad (key : IdealKey) :
    (fun publicParam a suffix => φ (key.prf H publicParam a suffix)) =
      key.prf (fun x => φ (H x)) := by
  funext publicParam a suffix
  cases a <;> simp [IdealKey.prf, map_pure]

theorem search_map_monad (st : StateA) (leafIndex : LeafIndex) (message : Message) :
    φ (search H st leafIndex message) = search (fun x => φ (H x)) st leafIndex message := by
  simp only [search, map_bind, randomizerBase_map_monad φ map_pure map_bind,
    findCodeword_map_monad φ map_pure map_bind, prf_map_monad φ map_pure]

omit [LawfulMonad m] [LawfulMonad m'] in
theorem chainEnds_map_monad (key : IdealKey) (publicParam : PublicParam) (layer : Layer)
    (e : UInt32) :
    φ (chainEnds H publicParam (key.prf H) layer e) =
      chainEnds (fun x => φ (H x)) publicParam (key.prf fun x => φ (H x)) layer e := by
  simp only [chainEnds, map_bind, chainStarts_map_monad φ map_pure map_bind,
    HashSig.ofFnInOrder_map_monad φ map_pure map_bind, chain_map_monad φ map_pure map_bind,
    prf_map_monad φ map_pure]

end Map

/-! ## The signer of the simulator -/

/-- A base input fixes its key and its seed. -/
theorem BaseKey.input_inj {k k' : BaseKey} {seed seed' : Digest}
    (h : k.input seed = k'.input seed') : k = k' ∧ seed = seed' := by
  obtain ⟨p, l, e, suffix⟩ := k
  obtain ⟨p', l', e', suffix'⟩ := k'
  obtain ⟨hp, haddress, hpayload⟩ := thInput_inj (Hash.Keccak.lanesBytes_injective h)
  cases haddress
  cases seed
  cases seed'
  simp only [Hash.Keccak.Lanes2.toArray] at hpayload
  obtain ⟨hprefix, hsuffix⟩ := Array.append_inj hpayload rfl
  simp only [List.toArray, Array.mk.injEq, List.cons.injEq, and_true] at hprefix
  obtain ⟨rfl, rfl⟩ := hprefix
  subst hp hsuffix
  exact ⟨rfl, rfl⟩

/-! ## The honest calls name only the seeds of the key -/

section Genuine

open EthLib.Cryptography.HashSig (HashInput)
open EthLib.Cryptography.Hash.Keccak (lanesBytes)

/-- At a base address, the payload starts with the seed of the key. -/
def GenuinePayload (key : IdealKey) (address : Address) (payload : Array UInt64) : Prop :=
  ∀ layer e, address = .rnd layer e → ∃ suffix, payload = (key.seed layer e).toArray ++ suffix

variable (p : IdealKey → HashInput → Prop) [∀ key, DecidablePred (p key)]
  (hp : ∀ key publicParam address payload, GenuinePayload key address payload →
    ¬ p key (lanesBytes (thInput publicParam address payload)))
include hp

theorem genuineCalls_H_thInput (key : IdealKey) (publicParam : PublicParam) (address : Address)
    (payload : Array UInt64) (hside : GenuinePayload key address payload) :
    IsQueryBoundP (Unforgeability.H (thInput publicParam address payload) :
      OracleComp XmssSecurity.HashSpec Lanes4) (p key) 0 := by
  simp [Unforgeability.H, Unforgeability.queryH, HashSig.queryLanes, HashSig.oracleHash,
    hp key publicParam address payload hside]

theorem genuineCalls_prf (key : IdealKey) (publicParam : PublicParam) (address : Address)
    (suffix : Array UInt64) :
    IsQueryBoundP (key.prf Unforgeability.H publicParam address suffix :
      OracleComp XmssSecurity.HashSpec Lanes4) (p key) 0 := by
  cases address <;> simp only [IdealKey.prf, isQueryBoundP_pure]
  exact genuineCalls_H_thInput p hp _ _ _ _ fun _ _ h => by cases h; exact ⟨suffix, rfl⟩

theorem genuineCalls_findCodeword (key : IdealKey) (publicParam : PublicParam) (layer : Layer)
    (e : UInt32)
    (msg : Array UInt64) (base : Randomizer) (c fuel : ℕ) :
    IsQueryBoundP (Internal.findCodeword Unforgeability.H publicParam layer e msg base c fuel :
      OracleComp XmssSecurity.HashSpec _) (p key) 0 := by
  unfold Internal.findCodeword
  refine findFirst_isQueryBoundP_zero _ _ (fun rho => ?_) _ _
  have happend : thInput publicParam (.msg layer e) msg ++ rho.toArray =
      thInput publicParam (.msg layer e) (msg ++ rho.toArray) := by
    simp [thInput, Array.append_assoc]
  simp only [hashTrials, isQueryBoundP_map_iff, happend]
  exact isQueryBoundP_bind_zero _ _
    (genuineCalls_H_thInput p hp key _ _ _ (by intro _ _ h; cases h)) fun _ =>
    isQueryBoundP_pure _ _ _

theorem genuineCalls_randomizerBase (key : IdealKey) (publicParam : PublicParam) (layer : Layer)
    (e : UInt32) (msg : Array UInt64) :
    IsQueryBoundP (randomizerBase publicParam (key.prf Unforgeability.H) layer e msg :
      OracleComp XmssSecurity.HashSpec _) (p key) 0 :=
  isQueryBoundP_bind_zero _ _ (genuineCalls_prf p hp _ _ _ _) fun _ => isQueryBoundP_pure _ _ _

end Genuine

open EthLib.Cryptography.HashSig (HashInput) in
/-- A commitment input, or a base input with another seed than the seed of the key. -/
def StrayInput (key : IdealKey) (x : HashInput) : Prop :=
  (∃ (publicParam : PublicParam) (e : UInt32) (seed : Digest),
      x = commitmentInput publicParam e seed) ∨
    ∃ (k : BaseKey) (seed : Digest), x = k.input seed ∧ seed ≠ key.seed k.2.1 k.2.2.1

end LeanXmssStaged
