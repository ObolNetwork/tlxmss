module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationRight
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.BindingTrace

/-!
# Proofs: the selection law of a new binding and the targets of the two lanes

A fresh base is a base input that the cache does not have at the new binding.
At a fresh base, the search selects a cached hit `y` with probability at most `W y / 2^128`.
The targets of the two lanes are stated on an instrumented prepared run.
The cached selection is charged only on a run with no guess of a seed.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal
open OracleComp.ProgramLogic.Relational

namespace LeanXmssStaged.CappedChain

open XmssSecurity (HashSpec OracleWorld Partner.IsHit Partner.W Randomness
    Rom.AdaptiveFreshDigestCollisionWith SecretKey SigningCacheTrace chainLength digestBits
    keygenStructuralTargetInput numChains romImpl winternitzBits)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-! ## The selection law at a fresh base -/

/-- The cache does not have the base input of the binding of leaf index `e` to the message. -/
def FreshBase (c : QueryCache HashSpec) (key : IdealKey) (e : Xmss.LeafIndex)
    (message : Xmss.Message) : Prop :=
  c (baseInput key.publicParam .bottom e (key.seed .bottom e) message.toArray) = none

/-- The search of a new binding in the random oracle, from a cache. -/
noncomputable def searchRun (key : IdealKey) (e : Xmss.LeafIndex) (message : Xmss.Message)
    (c : QueryCache HashSpec) : ProbComp (Option Found × QueryCache HashSpec) :=
  (simulateQ HashSpec.romImpl
    (liftM (searchOfKey Xmss.Unforgeability.H key e message) : OracleComp OracleWorld _)).run c

/-- The selection law of the actual binding step.

At a fresh base, the selected randomizer has the law of the binding of the model.
The request and the cache are fixed before the draw. -/
def SearchLawAtFreshBase : Prop :=
  ∀ (key : IdealKey) (secretKey : SecretKey) (c : QueryCache HashSpec) (e : Xmss.LeafIndex)
    (message : Xmss.Message), secretKey.parameter = toDigest key.publicParam →
    FreshBase c key e message →
    (fun x => x.1.map fun f => toRandomness f.1) <$> searchRun key e message c =ᵈ
      (fun z => z.1.result.map (·.randomness)) <$>
        (simulateQ romImpl
          (bindLeaf secretKey (toLeafIndex e) (toMessage message))).run c

/-! ## The targets of the lanes -/

/-- The result of an instrumented prepared run.

It has the outcome with the view, the ledger of the new bindings and the trace of the adversary.
The ledger is written during the run. A ledger that is chosen after the forgery gives no bound. -/
abbrev Instrumented := (Outcome × View) × SigningCacheTrace × List Event

/-- A binding of the ledger selected a randomizer whose digest was cached with another input. -/
def CachedSelection (x : Instrumented) : Prop :=
  ∃ t ∈ x.2.1, t.CachedSelectionCollision x.1.2.secretKey x.1.1.2

/-- The trace of the run has no guess of a seed. -/
def NoSeedGuess (x : Instrumented) : Prop :=
  ¬ SeedGuess x.1.1.1.1.2.key x.1.1.1.1.1 x.2.2

/-- The final cache has a structural collision that is fresh after the model key generation. -/
def StructuralCollision (x : Instrumented) : Prop :=
  Rom.AdaptiveFreshDigestCollisionWith x.1.2.cache x.1.1.2
    (keygenStructuralTargetInput x.1.2.secretKey x.1.2.cache)

end LeanXmssStaged.CappedChain
