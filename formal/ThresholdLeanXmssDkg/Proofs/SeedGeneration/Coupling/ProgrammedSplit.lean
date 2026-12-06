module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.ProgrammedFill

/-!
# Programmed seed generation at the commit round

The simulator writes dealer values between the commit prefix and the remaining rounds. Both
parts commute with interpretation of the operator roles.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E : Type}

section Phases

variable {m : Type → Type} [Monad m] (Ro : Roles (StreamWorld HashSpec C) m)
  (hash : Hash C (OracleComp (unifSpec + StreamWorld HashSpec C))) (D : Coalition C)
  (A : NetAdversary (StreamWorld HashSpec C) C E)

/-- The adversary starts, the operators draw their parts and the seed generation runs through
the commit round. -/
def coupleProgrammedPre : m (A.State × (C.Party → Parts C) ×
    (C.Party → Step (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C)) ×
    (C.Party → C.Party → Option (Msg E))) := do
  let state ← Ro.adversary A.start
  let parts ← Ro.honest (liftComp (OverPermutation.sequenceFin fun (_ : C.Party) =>
    (sampleParts : ProbComp (Parts C))) _)
  let steps ← startSteps Ro D fun i =>
    (seedGenWith hash i (parts i) : PartyM (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C))
  let (state, steps, sent) ← stepRound Ro D A state steps
  pure (state, parts, steps, sent)

/-- The rest of the seed generation after the commit round, and its vote. -/
def coupleProgrammedPost (state : A.State)
    (steps : C.Party → Step (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C)) :
    m (A.State × (C.Party → Option (Tsig.Keys C)) × Bool) := do
  let (state, keys) ← executeRounds Ro D A (setupRounds - 1) state steps
  let (state, ok) ← voteRound Ro D A state fun i => (keys i).map fun k => hash.voteSeed k.publicParam
  pure (state, keys, ok)

end Phases

/-- The views of the honest operators that the forger reads after the commit round. -/
def coupleProgrammedView (w : ForgerWorld HashSpec C) (D : Coalition C) (s : TableState C)
    (parts : C.Party → Parts C) {E : Type} (sent : C.Party → C.Party → Option (Msg E)) :
    C.Party → C.Party → Parts C := fun i j =>
  if j ∈ D.1 then readReveal .seedGen (w.extract s .seedGen (Msg.hashesOf (sent j i)) j i) i j
  else parts j

variable (aes : Aes)

/-- The dealer of the draws of the programmed seed phase. -/
def coupleProgrammedDealer (publicParam : BitVec 128) (seeds : C.Term → BitVec 256)
    (pairKeys : C.Pair → BitVec 256) : Tsig.Dealer C :=
  ⟨Tsig.lanes2 publicParam, fun T => Tsig.lanes4 (seeds T), fun p => Tsig.lanes4 (pairKeys p),
    zeroTop⟩

/-- The programmed phase draws the dealer values, runs the prefix, programs the table and
resumes seed generation. -/
theorem coupleProgrammed_seedPhaseProgrammed_eq (D : Coalition C)
    (A : NetAdversary (StreamWorld HashSpec C) C E) :
    seedPhaseProgrammed aes D A = (do
      let publicParam ← StateT.lift (liftM ($ᵗ BitVec 128 : ProbComp _) : OracleComp SetupSpec _)
      let seeds ← StateT.lift (liftM ($ᵗ (C.Term → BitVec 256) : ProbComp _) :
        OracleComp SetupSpec _)
      let pairKeys ← StateT.lift (liftM ($ᵗ (C.Pair → BitVec 256) : ProbComp _) :
        OracleComp SetupSpec _)
      let r ← coupleProgrammedPre (byteWorld aes).roles ((byteWorld aes).emulatedHash D) D A
      let s ← get
      let high ← (byteWorld (C := C) aes).roles.honest (liftM ($ᵗ BitVec 256 : ProbComp _))
      modify (programKeys (byteWorld aes) D (Tsig.lanes2 publicParam)
        (coalitionKeys D (coupleProgrammedDealer publicParam seeds pairKeys)) (Tsig.lanes4 high)
        (coupleProgrammedView (byteWorld aes) D s r.2.1 r.2.2.2))
      coupleProgrammedPost (byteWorld aes).roles ((byteWorld aes).emulatedHash D) D A r.1 r.2.2.1 :
        SetupM C _) := by
  unfold seedPhaseProgrammed seedGenEmulation coupleProgrammedPre coupleProgrammedPost
  simp only [bind_assoc, pure_bind]
  rfl

section Roles

/-- A program of the two roles in the world of the forger, under the lazy byte oracle, has the
law of the same program with both roles in the stream world, with the state map
`tableWorld`. -/
theorem coupleProgrammed_run_tableWorld_roles {α : Type} (oa : OracleComp (RoleSpec C) α)
    (s : TableState C) (cache : HashSpec.QueryCache) :
    (fun z => (z.1.1, tableWorld z.2 z.1.2)) <$>
        (simulateQ HashSpec.romImpl ((simulateQ ((byteWorld (C := C) aes).streamCall true +
          (byteWorld (C := C) aes).streamCall false) oa).run s)).run cache =
      (simulateQ (worldImpl (hs := HashSpec) (C := C) + worldImpl (hs := HashSpec) (C := C) :
        QueryImpl (RoleSpec C) (StateT (World HashSpec C) ProbComp)) oa).run (tableWorld cache s) := by
  induction oa using OracleComp.inductionOn generalizing s cache with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rcases t with t | t
    · simp only [QueryImpl.add_apply_inl]
      rw [← run_tableWorld_query aes true t s cache, bind_map_left]
      exact bind_congr fun z => ih z.1.1 z.1.2 z.2
    · simp only [QueryImpl.add_apply_inr]
      rw [← run_tableWorld_query aes false t s cache, bind_map_left]
      exact bind_congr fun z => ih z.1.1 z.1.2 z.2

/-- Both roles in the stream world are the public roles in the stream world. -/
theorem coupleProgrammed_simulateQ_worldImpl_add {α : Type} (oa : OracleComp (RoleSpec C) α) :
    simulateQ (worldImpl (hs := HashSpec) (C := C) + worldImpl (hs := HashSpec) (C := C) :
        QueryImpl (RoleSpec C) (StateT (World HashSpec C) ProbComp)) oa =
      simulateQ worldImpl (simulateQ (QueryImpl.ofLift (unifSpec + StreamWorld HashSpec C)
        (OracleComp (unifSpec + StreamWorld HashSpec C)) +
        QueryImpl.ofLift (unifSpec + StreamWorld HashSpec C)
          (OracleComp (unifSpec + StreamWorld HashSpec C))) oa) := by
  refine (QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => ?_) oa).symm
  rcases t with t | t
  · simp only [QueryImpl.add_apply_inl, QueryImpl.ofLift_apply, simulateQ_spec_query]
  · simp only [QueryImpl.add_apply_inr, QueryImpl.ofLift_apply, simulateQ_spec_query]

variable {E : Type} (hash : Hash C (OracleComp (unifSpec + StreamWorld HashSpec C))) (D : Coalition C)
  (A : NetAdversary (StreamWorld HashSpec C) C E)

/-- Interpreting the roles commutes with running the commit prefix. -/
theorem coupleProgrammedPre_through {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl (RoleSpec C) m) :
    coupleProgrammedPre ((univRoles C).through impl) hash D A =
      simulateQ impl (coupleProgrammedPre (univRoles C) hash D A) := by
  unfold coupleProgrammedPre
  simp only [simulateQ_bind, simulateQ_pure, ThresholdLeanXmss.Dkg.simulateQ_startSteps,
    ThresholdLeanXmss.Dkg.simulateQ_stepRound]
  rfl

/-- Interpreting the roles commutes with running the rounds after commitment. -/
theorem coupleProgrammedPost_through {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl (RoleSpec C) m) (state : A.State)
    (steps : C.Party → Step (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C)) :
    coupleProgrammedPost ((univRoles C).through impl) hash D A state steps =
      simulateQ impl (coupleProgrammedPost (univRoles C) hash D A state steps) := by
  unfold coupleProgrammedPost
  simp only [simulateQ_bind, simulateQ_pure, ThresholdLeanXmss.Dkg.simulateQ_executeRounds,
    ThresholdLeanXmss.Dkg.simulateQ_voteRound]

end Roles

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing
