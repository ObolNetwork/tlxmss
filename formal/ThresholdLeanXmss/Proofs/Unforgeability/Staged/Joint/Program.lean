module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Joint.Step
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Joint.Lanes

/-!
# The handlers of the joint program

The joint program is the right-hand program of the first lane with no seed in its start.

A seed-shaped own hash call goes to the seed simulator, and each other one goes to the first lane.

So each own hash call costs at most one hazard of the shared fuel.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LeanXmssStaged

open OracleComp OracleSpec ENNReal OracleComp.ProgramLogic.Relational
open EthLib EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashInput HashOutput ofDigestLanes)
open XmssSecurity.FirstLaneOracleSimulation
open LeanXmssStaged.CappedChain (JointIndex JointWorld jointTable liftSeed liftChain RightStart
  RightState rightSignerImpl rightBindingDraws)
open XmssSecurity.CappedChain (GlobalChainValueIndex GlobalCausalHashState GlobalFirstLaneWorld
  globalFirstLaneOracleExecution)

-- Unfolding the tree height would build the whole tree when a term is checked.
attribute [local irreducible] LAYER_HEIGHT

/-! ## The state and the own hash call -/

/-- The state of the joint program, with the state of the first lane and the private table of bases.

It also holds the seeds that the program has from a reveal. -/
structure JointState where
  right : RightState
  derived : BaseKey → Option HashOutput
  opened : SI → Option (BitVec 128)

/-- The two caches of the seed simulator in the joint state.

The public cache is the cache of the first lane. -/
def JointState.hash (s : JointState) : SimHash := ⟨s.right.causal.cache, s.derived⟩

/-- The joint state with new caches of the seed simulator. -/
def JointState.withHash (s : JointState) (h : SimHash) : JointState :=
  { s with
    right := { s.right with causal := s.right.causal.setCache h.cache }
    derived := h.derived }

/-- A step of the seed simulator on the joint state. -/
def onSeedHash (s : JointState) (step : OracleComp (World SI) (HashOutput × SimHash)) :
    OracleComp JointWorld (HashOutput × JointState) :=
  (fun z => (z.1, s.withHash z.2)) <$> liftSeed step

/-- An own hash call that names the seed of index `i`, on the joint state. -/
def jointNamed (x : HashInput) (i : SI) (d : Digest) (known : SimM SimHash HashOutput)
    (s : JointState) : OracleComp JointWorld (HashOutput × JointState) :=
  match s.opened i with
  | some v =>
      if ofDigestLanes v = d then onSeedHash s (known.run s.hash)
      else onSeedHash s ((publicHash x).run s.hash)
  | none => onSeedHash s (probeQuery i (seedBits d) >>= fun _ => (publicHash x).run s.hash)

/-- The planted word of the commitment of key `e`, at the public parameter of the start. -/
def jointWord (r : RightStart) (x : HashInput) (publicParam : PublicParam) (e : UInt32) :
    SimM SimHash HashOutput :=
  if publicParam = r.key.publicParam then pure (r.commitmentWords e.toFin) else publicHash x

/-- An own hash call of the first lane, in the joint world. It names no seed. -/
def jointPlain (r : RightStart) (x : HashInput) (s : JointState) :
    OracleComp JointWorld (HashOutput × JointState) :=
  (fun z => (z.1, { s with right := { s.right with causal := z.2 } })) <$>
    liftChain (globalFirstLaneOracleExecution r.view r.edgeHigh (.inr x) s.right.causal)

/-- An own hash call of the adversary in the joint program.

A commitment input and a base input name a seed, and each other input is a call of the first lane.
-/
def jointOwnHash (r : RightStart) (x : HashInput) (s : JointState) :
    OracleComp JointWorld (HashOutput × JointState) :=
  (commitmentParts x).elim
    ((baseParts x).elim
      (jointPlain r x s)
      fun b => jointNamed x (seedIndex b.1.2.1 b.1.2.2.1) b.2 (derivedHash b.1) s)
    fun c => jointNamed x (seedIndex .bottom c.2.1) c.2.2 (jointWord r x c.1 c.2.1) s

theorem jointOwnHash_plain (r : RightStart) (s : JointState) {x : HashInput}
    (hc : commitmentParts x = none) (hb : baseParts x = none) :
    jointOwnHash r x s = jointPlain r x s := by
  unfold jointOwnHash
  rw [hc, hb, Option.elim_none, Option.elim_none]

theorem jointOwnHash_base (r : RightStart) (s : JointState) {x : HashInput} {b : BaseKey × Digest}
    (hc : commitmentParts x = none) (hb : baseParts x = some b) :
    jointOwnHash r x s = jointNamed x (seedIndex b.1.2.1 b.1.2.2.1) b.2 (derivedHash b.1) s := by
  unfold jointOwnHash
  rw [hc, hb, Option.elim_none, Option.elim_some]

theorem jointOwnHash_commitment (r : RightStart) (s : JointState) {x : HashInput}
    {c : PublicParam × UInt32 × Digest} (hc : commitmentParts x = some c) :
    jointOwnHash r x s =
      jointNamed x (seedIndex .bottom c.2.1) c.2.2 (jointWord r x c.1 c.2.1) s := by
  unfold jointOwnHash
  rw [hc, Option.elim_some]

/-- The planted word makes no guess. -/
theorem noGuess_jointWord (r : RightStart) (x : HashInput) (publicParam : PublicParam)
    (e : UInt32) (h : SimHash) : NoGuess ((jointWord r x publicParam e).run h) := by
  unfold jointWord
  split
  · exact isQueryBoundP_pure _ _ _
  · exact noGuess_publicHash _ _

/-- An own hash call that names a seed costs at most one hazard. -/
theorem jointNamed_fuel (x : HashInput) (i : SI) (d : Digest) (known : SimM SimHash HashOutput)
    (hknown : ∀ h, NoGuess (known.run h)) (s : JointState) :
    IsQueryBoundP (jointNamed x i d known s) IsHazardQuery 1 := by
  have hzero : ∀ step : OracleComp (World SI) (HashOutput × SimHash), NoGuess step →
      IsQueryBoundP (onSeedHash s step) IsHazardQuery 1 := fun step hstep => by
    unfold onSeedHash
    rw [isQueryBoundP_map_iff]
    exact (isQueryBoundP_reindex _ _ _ hstep).mono (Nat.zero_le _)
  unfold jointNamed
  split
  · split
    · exact hzero _ (hknown _)
    · exact hzero _ (noGuess_publicHash _ _)
  · unfold onSeedHash
    rw [isQueryBoundP_map_iff]
    refine isQueryBoundP_reindex _ _ _ ?_
    simp only [probeQuery]
    rw [isQueryBoundP_query_bind_iff]
    refine ⟨Or.inr Nat.one_pos, fun _ => ?_⟩
    simp only [IsHazardQuery, ↓reduceIte, Nat.sub_self]
    exact noGuess_publicHash _ _

/-- An own hash call of the first lane costs at most one hazard in the joint world. -/
theorem jointPlain_fuel (r : RightStart) (x : HashInput) (s : JointState) :
    IsQueryBoundP (jointPlain r x s) IsHazardQuery 1 := by
  unfold jointPlain
  rw [isQueryBoundP_map_iff]
  exact isQueryBoundP_reindex _ _ _
    (XmssSecurity.CappedChain.globalFirstLaneAttackerHashQueryFromHigh_hazardBound _ _ x
      s.right.causal)

/-- An own hash call of the joint program costs at most one hazard of the shared fuel.

A call that names a seed calls no first lane, and a call of the first lane names no seed. -/
theorem jointOwnHash_fuel (r : RightStart) (x : HashInput) (s : JointState) :
    IsQueryBoundP (jointOwnHash r x s) IsHazardQuery 1 := by
  rcases hc : commitmentParts x with _ | c
  · rcases hb : baseParts x with _ | b
    · rw [jointOwnHash_plain r s hc hb]
      exact jointPlain_fuel r x s
    · rw [jointOwnHash_base r s hc hb]
      exact jointNamed_fuel _ _ _ _ (noGuess_derivedHash _) s
  · rw [jointOwnHash_commitment r s hc]
    exact jointNamed_fuel _ _ _ _ (noGuess_jointWord r x _ _) s

/-! ## The disclosure -/

/-- The hash of the signer in the joint program. A base input reads the private table with no seed.

Each other input is the hash of the signer of the first lane. -/
def jointSignerImpl (r : RightStart) :
    QueryImpl HashSig.OracleWorld
      (StateT (GlobalCausalHashState × (BaseKey → Option HashOutput)) (OracleComp JointWorld))
  | .inl n => fun st => (fun z => (z.1, (z.2, st.2))) <$>
      liftChain ((rightSignerImpl r (.inl n)).run st.1)
  | .inr x => fun st =>
      match baseParts x with
      | some b => (fun z => (z.1, (st.1, z.2.derived))) <$>
          liftSeed ((derivedHash b.1).run ⟨st.1.cache, st.2⟩)
      | none => (fun z => (z.1, (z.2, st.2))) <$>
          liftChain ((rightSignerImpl r (.inr x)).run st.1)

/-- The answer of the joint program to `opening`. The search runs on the key with no seed.

The seed of the reply is a reveal of the joint world. -/
def jointOpening (r : RightStart) (e : LeafIndex) (m : Message) (s : JointState) :
    OracleComp JointWorld (Option AnswerA × JointState) := do
  let d ← (simulateQ (jointSignerImpl r) (rightBindingDraws r s.right (.opening e m))).run
    (s.right.causal, s.derived)
  let next : JointState :=
    { s with
      right := { s.right with bound := d.1.1, found := d.1.2, causal := d.2.1 }
      derived := d.2.2 }
  if (s.right.bound e).any (· != m) then pure (none, next)
  else do
    let v ← revealQuery (Sum.inr (seedIndex .bottom e) : JointIndex)
    pure (some (.opening e (ofDigestLanes v)),
      { next with opened := Function.update next.opened (seedIndex .bottom e) (some v) })

/-! ## A win from a coupling, and the guess bound -/

/-- A win is a hit of the right side or a fresh event of the left side, from one coupling. -/
theorem prEvent_le_add_of_relTriple {α β : Type} {oa : ProbComp α} {ob : ProbComp β}
    {R : α → β → Prop} (h : RelTriple oa ob R) {win fresh : α → Prop} {hit : β → Prop}
    (himp : ∀ a b, R a b → win a → hit b ∨ fresh a) :
    Pr{let a ← oa}[win a] ≤ Pr{let b ← ob}[hit b] + Pr{let a ← oa}[fresh a] := by
  classical
  calc Pr{let a ← oa}[win a] ≤ Pr{let a ← oa}[(win a ∧ ¬ fresh a) ∨ fresh a] := by
        refine prEvent_mono_of_support _ _ _ fun a _ hw => ?_
        by_cases hf : fresh a
        · exact Or.inr hf
        · exact Or.inl ⟨hw, hf⟩
    _ ≤ Pr{let a ← oa}[win a ∧ ¬ fresh a] + Pr{let a ← oa}[fresh a] := prEvent_or_le _ _ _
    _ ≤ _ := add_le_add
        (prEvent_le_of_relTriple h fun a b hR hw => (himp a b hR hw.1).resolve_right hw.2) le_rfl

/-- A run of the eager game with a trace. -/
abbrev LaneRun := IdealKey × PublicKeyA × List Event × SufCma.Forgery Message AnswerA × Bool

/-- The adversary makes at most `q` own hash calls and at most `maxRequestsA` requests. -/
def Bounded (q : ℕ) (adversary : CappedChain.AdvD) : Prop :=
  (∀ publicKey, IsQueryBoundP (adversary.main publicKey)
    (SufCma.IsAdversaryHash XmssSecurity.HashSpec RequestA AnswerA) q) ∧
  ∀ publicKey, IsQueryBoundP (adversary.main publicKey)
    (SufCma.IsAdversaryRequest XmssSecurity.HashSpec RequestA AnswerA) maxRequestsA

/-- Each program of the joint world has the guess bound `(q + 463) / 2^128`.

The bound is on its enforced trace, so the guess lane has no premise on the program. -/
theorem jointHit_le {γ : Type} (q : ℕ) (program : OracleComp JointWorld γ) :
    Pr{let y ← eagerExperiment program}[
        CombinedHit y.1 (enforceHazardTrace (q + 172 + 290 + 1) y.2.2)] ≤
      ((q + 172 + 290 + 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128 := by
  refine (LeanXmssStaged.CappedChain.jointEnforcedHit_probability_le _ _).trans_eq ?_
  rw [div_eq_mul_inv, ← ENNReal.inv_pow]
  norm_num [XmssSecurity.digestBits]

end LeanXmssStaged

namespace LeanXmssStaged.CappedChain

open XmssSecurity XmssSecurity.CappedChain

open _root_.OracleComp
open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-! ## The start of the joint program, as a named statement -/

open Classical in
/-- The private table of the joint start. It has the top bases at the roots of the view. -/
def jointDerivedStart (r : RightStart) : BaseKey → Option HashOutput := fun b =>
  if h : ∃ t : TopIndex, b = (r.key.publicParam, Xmss.Layer.top, ofTopIndex t,
      (ofDigest (Concrete.bottomRoot r.view.cache r.view.secretKey t)).toArray) then
    some (r.topWords (Classical.choose h))
  else none

end LeanXmssStaged.CappedChain
