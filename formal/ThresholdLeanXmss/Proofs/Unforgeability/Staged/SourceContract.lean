module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.EndpointContract
public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.Bridge.Basic

/-!
# Proofs: the source of the staged signer against a reference replay

A source state matches a view of the model key generation at a cache and a log of requests.
The cache replays the whole public reply of `answerA` at each entry of the log.
Key generation with every tree fetched in private gives the start of this relation.
-/

@[expose] public section

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational

namespace LeanXmssStaged.CappedChain

open XmssSecurity (ChainIndex ChainKey Digest HashSpec OracleWorld topLifetime)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability
open DeterministicSigning (Resolves)

/-- The view of the model key generation. -/
abbrev View := ProgrammedGlobalChainKeygenView

/-- The right side of the stable coupling of the model key generation. -/
abbrev StableRight := (View × (GlobalChainValueIndex → Digest)) × (GlobalChainEdgeIndex → Digest)

/-- The log of the requests of the actual game. -/
abbrev SLog := QueryLog (SufCma.SigningSpec RequestA AnswerA)

/-! ## The reference replay -/

/-- The cache replays `answerA` at each entry of the log, with its whole reply and its next
state. -/
inductive RefPrefix (c : QueryCache HashSpec) : StateA → SLog → StateA → Prop
  | nil (s) : RefPrefix c s [] s
  | snoc {s t u l q a} : RefPrefix c s l t →
      Resolves c (answerA Xmss.Unforgeability.H t q) (a, u) →
      RefPrefix c s (l ++ [⟨q, a⟩]) u

/-- A source state matches a view of the model key generation at a cache and a log. -/
def SourceAt (v : View) (pk : PublicKeyA) (initial st : StateE)
    (c : QueryCache HashSpec) (l : SLog) : Prop :=
  -- The published key and the top ends are those of the view, and the cache holds its cache.
  PublicStartMatches pk v ∧ v.cache ≤ c ∧
  -- The state has the ideal key of key generation and one `P`, the parameter of the view.
  st.key = initial.key ∧
  st.secretKey.publicParam = st.key.publicParam ∧
  toDigest initial.key.publicParam = v.secretKey.parameter ∧
  -- The cache replays key generation.
  Resolves c (keyGenFromIdeal Xmss.Unforgeability.H initial.key) (pk, initial.toStateA) ∧
  -- The chain starts are those of the view.
  (∀ (key : ChainKey) (i : ChainIndex),
    let layer := key.elim (fun _ => Xmss.Layer.bottom) (fun _ => Xmss.Layer.top)
    let e := key.elim ofLeafIndex ofTopIndex
    let starts := Xmss.chainStarts (m := Id) initial.key.publicParam
      (initial.key.prf (fun _ => pure ⟨0, 0, 0, 0⟩)) layer e
    toDigest (starts.run[i.val]) = v.secretKey.keyChainStart key i) ∧
  -- The cache replays the log, and the kept result of each binding.
  RefPrefix c initial.toStateA l st.toStateA ∧
  (∀ e m, st.bound e = some m →
    Resolves c (search Xmss.Unforgeability.H st.toStateA e m) (st.found e)) ∧
  -- The cache replays each `tree`, and its reply is the reply of the view.
  (∀ b, ∃ a t, Resolves c (answerA Xmss.Unforgeability.H st.toStateA (.tree b)) (a, t) ∧
    TreeReplyMatches st.key v b a)

/-- One request of a handler replays `answerA` and keeps the source relation. -/
def SourceStepAt (sign : StateE → RequestA → OracleComp OracleWorld (Option AnswerA × StateE))
    (q : RequestA) : Prop :=
  ∀ v pk initial st c l, SourceAt v pk initial st c l →
    ∀ x ∈ support ((simulateQ HashSpec.romImpl (sign st q)).run c),
      Resolves x.2 (answerA Xmss.Unforgeability.H st.toStateA q) (x.1.1, x.1.2.toStateA) ∧
      SourceAt v pk initial x.1.2 x.2 (l ++ [⟨q, x.1.1⟩])

/-- Each request of a handler replays `answerA` and keeps the source relation. -/
def SourceStepOf (sign : StateE → RequestA → OracleComp OracleWorld (Option AnswerA × StateE)) :
    Prop :=
  ∀ q, SourceStepAt sign q

/-- Each request of the eager signer replays `answerA` and keeps the source relation. -/
def SourceStep : Prop := SourceStepOf schemeEager.sign

/-! ## The start -/

/-- Key generation, then one private fetch of each tree from the state of key generation.

It returns the keys of key generation. The fetches only fill the random oracle. -/
noncomputable def WarmKeys : OracleComp OracleWorld (PublicKeyA × StateE) := do
  let ks ← keyGenE
  let _ ← Xmss.ofFnInOrder topLifetime fun b => schemeEager.sign ks.2 (.tree b)
  pure ks

/-- The keys and the cache of the start. -/
abbrev Input := (PublicKeyA × StateE) × QueryCache HashSpec

/-- A joint law of the start of the source and a view of the model key generation. -/
abbrev StartLaw := ProbComp (Input × View)

/-- The monitored state of the start, with the top ends revealed.

Its cache also has each entry of the source cache that the model key generation did not make. -/
noncomputable def startAt (v : View) (w : StableRight) (c : QueryCache HashSpec) :
    GlobalMonitoredCausalState :=
  let s := globalFilteredCausalKeygenState w.1.1
  let ext := QueryCache.ofFn fun i =>
    if (v.cache i).isNone then (s.cache i).orElse (fun _ => c i) else s.cache i
  ⟨globalIndicesRevealResult v.table topEndIndices {s with cache := ext},
    globalIndicesRevealTrace v.table topEndIndices⟩

/-- The start law couples the prepared source with the model key generation.

Its marginals are the prepared key generation and the model key generation.
Each of its results has the source relation, the monitored relation and the coverage. -/
def Starts (j : StartLaw) : Prop :=
  (Prod.fst <$> j) =ᵈ ((simulateQ HashSpec.romImpl WarmKeys).run ∅) ∧
  (Prod.snd <$> j) =ᵈ trajectoryProgrammedGlobalChainKeygen ∧
  ∀ z ∈ support j, let x := z.1; let v := z.2
    SourceAt v x.1.1 x.1.2 x.1.2 x.2 [] ∧
    ∀ w : StableRight, ProgrammedGlobalChainKeygenBaseHighStableRelation v w →
      w.1.1 ∈ support trajectoryProgrammedGlobalChainKeygen →
      let s := startAt v w x.2
      GlobalMonitoredFilteredStateRelation v w.1 x.2 s ∧
      GlobalMonitoredCausalStateCovered {i | Released x.2 v.secretKey [] i} s

end LeanXmssStaged.CappedChain
