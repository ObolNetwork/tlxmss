module

public import ThresholdLeanXmssDkg.Proofs.Mpc.HiddenKeys.Presampling
public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.PostHops

/-!
# The seed phase with its ghost output

The seed phase that also returns the view of each honest operator that keeps keys.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {κ : Type} {G : OracleSpec κ}

section Ghost

variable (hash : Hash C (OracleComp (unifSpec + hs)))

/-- `commitRevealEcho` that also returns the view of the operator after the reveal round. -/
def commitRevealEchoGhost (phase : Phase) (i : C.Party) (own : Parts C) :
    PartyM hs C E G ((Seed × (C.Term → Seed) × (C.Party → Seed)) × (C.Party → Parts C)) := do
  let commitments ← localStep (C.parties.mapM fun j => hash.commit phase i j
      (revealTo phase own i j))
  let committed ← exchange fun j => if j = i then none else some
      (.hashes [commitments.getD j.val zeroSeed])
  let revealed ← exchange fun j => if j = i then none else some (.hashes (revealTo phase own i j))
  let opens ← localStep (C.parties.mapM fun j => hash.commit phase j i (Msg.hashesOf (revealed j)))
  require (∀ j, j ≠ i → (Msg.hashesOf (revealed j)).length = (revealTo phase own j i).length ∧
    [opens.getD j.val zeroSeed] = Msg.hashesOf (committed j))
  let view := fun j => if j = i then own else readReveal phase (Msg.hashesOf (revealed j)) i j
  let keys ← localStep (deriveKeys hash phase i view)
  let shared ← localStep (C.parties.mapM fun j => hash.sharedKeys phase
      ((sharedTerms i j).map keys.2.1))
  let echo := fun j => (if phase = .seedGen then [keys.1] else []) ++ [shared.getD j.val zeroSeed]
  let received ← exchange fun j => if j = i then none else some (.hashes (echo j))
  require (∀ j, j ≠ i → Msg.hashesOf (received j) = echo j)
  pure (keys, view)

/-- The seed generation of operator `i` with its view as a ghost output. -/
def seedGenGhost (i : C.Party) : PartyM hs C E G (Tsig.Keys C × (C.Party → Parts C)) := do
  let own ← localStep (liftComp sampleParts _)
  let (k, view) ← commitRevealEchoGhost hash .seedGen i own
  pure (⟨halfOf 0 k.1, k.2.1, k.2.2⟩, view)

private theorem commitRevealEchoGhost_fst (phase : Phase) (i : C.Party) (own : Parts C) :
    Prod.fst <$> (commitRevealEchoGhost hash phase i own : PartyM hs C E G _) =
      commitRevealEcho hash phase i own := by
  unfold commitRevealEchoGhost commitRevealEcho
  simp only [map_bind, map_pure]

private theorem seedGenGhost_fst (i : C.Party) :
    Prod.fst <$> (seedGenGhost hash i : PartyM hs C E G _) = seedGen hash i := by
  unfold seedGenGhost seedGen seedGenWith
  simp only [map_bind]
  refine bind_congr fun own => ?_
  rw [← commitRevealEchoGhost_fst hash .seedGen i own, bind_map_left]
  simp only [map_pure]

variable (D : Coalition C)

/-- `seedPhase` with the view of each honest operator that keeps keys as a ghost output. -/
def seedPhaseGhost (A : NetAdversary hs C E) :
    OracleComp (unifSpec + hs) ((A.State × (C.Party → Option (Tsig.Keys C)) × Bool) ×
      (C.Party → Option (C.Party → Parts C))) := do
  let state ← A.start
  let (state, out) ← executePhase publicRoles D A setupRounds state fun i =>
    (seedGenGhost hash i : PartyM hs C E RealSpec (Tsig.Keys C × (C.Party → Parts C)))
  let keys := fun i => (out i).map Prod.fst
  let (state, ok) ← voteRound publicRoles D A state fun i => (keys i).map fun k =>
    hash.voteSeed k.publicParam
  pure ((state, keys, ok), fun i => (out i).map Prod.snd)

/-- **The seed phase is the first component of its ghost form.** -/
theorem seedPhaseGhost_fst (A : NetAdversary hs C E) :
    Prod.fst <$> seedPhaseGhost hash D A = seedPhase hash D A := by
  unfold seedPhaseGhost seedPhase
  have hprog : (fun i => (seedGen hash i : PartyM hs C E RealSpec (Tsig.Keys C))) =
      fun i => Prod.fst <$> (seedGenGhost hash i : PartyM hs C E RealSpec _) :=
    funext fun i => (seedGenGhost_fst hash i).symm
  rw [hprog]
  simp only [map_bind, map_pure]
  refine bind_congr fun state => ?_
  rw [executePhase_publicRoles_map, bind_map_left]

end Ghost

/-- A pointwise bound on the difference between continuations bounds the difference after
averaging over their common first draw. -/
theorem abs_prEvent_bind_sub_le {X : Type} (μ : ProbComp X) (k0 k1 kh : X → ProbComp Bool)
    (h : ∀ x, |(Pr{let b ← k0 x}[b = true]).toReal - (Pr{let b ← k1 x}[b = true]).toReal| ≤
      (Pr{let b ← kh x}[b = true]).toReal) :
    |(Pr{let b ← μ >>= k0}[b = true]).toReal - (Pr{let b ← μ >>= k1}[b = true]).toReal| ≤
      (Pr{let b ← μ >>= kh}[b = true]).toReal := by
  have lift : ∀ (ka kb : X → ProbComp Bool), (∀ x, (Pr{let b ← ka x}[b = true]).toReal ≤
      (Pr{let b ← kb x}[b = true]).toReal + (Pr{let b ← kh x}[b = true]).toReal) →
      (Pr{let b ← μ >>= ka}[b = true]).toReal ≤
        (Pr{let b ← μ >>= kb}[b = true]).toReal + (Pr{let b ← μ >>= kh}[b = true]).toReal := by
    intro ka kb hab
    have pointwise : ∀ x, Pr{let b ← ka x}[b = true] ≤
        Pr{let b ← kb x}[b = true] + Pr{let b ← kh x}[b = true] := fun x => by
      rw [← ENNReal.toReal_le_toReal (prEvent_ne_top _)
        (ENNReal.add_ne_top.2 ⟨prEvent_ne_top _, prEvent_ne_top _⟩),
        ENNReal.toReal_add (prEvent_ne_top _) (prEvent_ne_top _)]
      exact hab x
    have bound := prEvent_bind_le_add_of_forall_le μ ka kb kh (· = true) (· = true) (· = true)
      pointwise
    rw [← ENNReal.toReal_add (prEvent_ne_top _) (prEvent_ne_top _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨prEvent_ne_top _, prEvent_ne_top _⟩) bound
  have h01 := lift k0 k1 fun x => by linarith [(abs_le.1 (h x)).2]
  have h10 := lift k1 k0 fun x => by linarith [(abs_le.1 (h x)).1]
  rw [abs_le]
  constructor <;> linarith

end ThresholdLeanXmss.Mpc
