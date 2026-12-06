module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.ProgrammedWrites
public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.ProgrammedReal
public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.Programmed
public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.ProgrammedAgreement
public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.ProgrammedForger

/-!
# The programmed seed phase is the real seed phase
Under the lazy byte oracle, the programmed seed phase and its continuation have the same law
as the real seed phase on the hidden hash in the stream world.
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

variable {C : Committee} {E : Type} (aes : Aes)

section Setup

private theorem coupleProgrammed_run_setup_bind {α β : Type} (X : SetupM C α) (f : α → SetupM C β)
    (s : TableState C) (c : HashSpec.QueryCache) :
    (simulateQ HashSpec.romImpl ((X >>= f).run s)).run c =
      (simulateQ HashSpec.romImpl (X.run s)).run c >>= fun z =>
        (simulateQ HashSpec.romImpl ((f z.1.1).run z.1.2)).run z.2 := by
  simp only [StateT.run_bind, simulateQ_bind]

private theorem coupleProgrammed_run_draw {β : Type} (x : ProbComp β) (s : TableState C)
    (c : HashSpec.QueryCache) :
    (simulateQ HashSpec.romImpl ((StateT.lift (liftM x : OracleComp SetupSpec β) : SetupM C β).run
      s)).run c = (fun a => ((a, s), c)) <$> x := by
  rw [StateT.run_lift, simulateQ_bind, StateT.run_bind, OracleSpec.simulateQ_romImpl_liftM_run,
    bind_map_left]
  simp [map_eq_bind_pure_comp]

private theorem coupleProgrammed_run_get (s : TableState C) (c : HashSpec.QueryCache) :
    (simulateQ HashSpec.romImpl ((get : SetupM C (TableState C)).run s)).run c = pure ((s, s), c) :=
  rfl

private theorem coupleProgrammed_run_modify (g : TableState C → TableState C) (s : TableState C)
    (c : HashSpec.QueryCache) :
    (simulateQ HashSpec.romImpl ((modify g : SetupM C PUnit).run s)).run c = pure (((), g s), c) :=
  rfl

private theorem coupleProgrammed_run_honest_coins {β : Type} (x : ProbComp β) (s : TableState C)
    (c : HashSpec.QueryCache) :
    (simulateQ HashSpec.romImpl (((byteWorld (C := C) aes).roles.honest
      (liftM x : OracleComp (unifSpec + StreamWorld HashSpec C) β)).run s)).run c =
        (fun a => ((a, s), c)) <$> x := by
  show (simulateQ HashSpec.romImpl ((simulateQ ((byteWorld (C := C) aes).streamCall false)
    (liftComp x (unifSpec + StreamWorld HashSpec C))).run s)).run c = _
  induction x using OracleComp.inductionOn generalizing s c with
  | pure a => simp
  | query_bind t k ih =>
    rw [liftComp_bind, simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind]
    have hq : (simulateQ HashSpec.romImpl ((simulateQ ((byteWorld (C := C) aes).streamCall false)
        (liftComp (liftM (OracleSpec.query t) : ProbComp _)
          (unifSpec + StreamWorld HashSpec C))).run s)).run c =
        (fun a => ((a, s), c)) <$> (liftM (OracleSpec.query t) : ProbComp _) := rfl
    rw [hq, bind_map_left, map_bind]
    exact bind_congr fun a => ih a s c

/-- A program of the two roles in the world of the forger, with a continuation on the world of
its tables, is the program on the public roles in the stream world. -/
private theorem coupleProgrammed_roles_world {α β : Type} (Y : OracleComp (RoleSpec C) α)
    (G : α → World HashSpec C → ProbComp β) (s : TableState C) (c : HashSpec.QueryCache) :
    ((simulateQ HashSpec.romImpl ((simulateQ ((byteWorld (C := C) aes).streamCall true +
        (byteWorld (C := C) aes).streamCall false) Y).run s)).run c >>= fun z =>
          G z.1.1 (tableWorld z.2 z.1.2)) =
      ((simulateQ worldImpl (simulateQ (QueryImpl.ofLift (unifSpec + StreamWorld HashSpec C)
        (OracleComp (unifSpec + StreamWorld HashSpec C)) +
        QueryImpl.ofLift (unifSpec + StreamWorld HashSpec C)
          (OracleComp (unifSpec + StreamWorld HashSpec C))) Y)).run (tableWorld c s) >>= fun p =>
            G p.1 p.2) := by
  rw [← coupleProgrammed_simulateQ_worldImpl_add, ← coupleProgrammed_run_tableWorld_roles aes Y s c,
    bind_map_left]

variable (hash : Hash C (OracleComp (unifSpec + StreamWorld HashSpec C))) (D : Coalition C)
  (A : NetAdversary (StreamWorld HashSpec C) C E)

private theorem coupleProgrammed_pre_world {β : Type}
    (G : A.State × (C.Party → Parts C) ×
      (C.Party → Step (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C)) ×
      (C.Party → C.Party → Option (Msg E)) → World HashSpec C → ProbComp β)
    (s : TableState C) (c : HashSpec.QueryCache) :
    ((simulateQ HashSpec.romImpl ((coupleProgrammedPre (byteWorld (C := C) aes).roles hash D A).run
        s)).run c >>= fun z => G z.1.1 (tableWorld z.2 z.1.2)) =
      ((simulateQ worldImpl (coupleProgrammedPre publicRoles hash D A)).run (tableWorld c s) >>= fun p =>
        G p.1 p.2) := by
  rw [← univRoles_through_roles, coupleProgrammedPre_through, coupleProgrammed_roles_world,
    ← coupleProgrammedPre_through, univRoles_through_public]

private theorem coupleProgrammed_post_world
    (rest : A.State × (C.Party → Option (Tsig.Keys C)) × Bool →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool)
    (state : A.State) (steps : C.Party → Step (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C))
    (s : TableState C) (c : HashSpec.QueryCache) :
    ((simulateQ HashSpec.romImpl ((coupleProgrammedPost (byteWorld (C := C) aes).roles hash D A state
        steps).run s)).run c >>= fun z => (simulateQ worldImpl (rest z.1.1)).run' (tableWorld z.2 z.1.2)) =
      (simulateQ worldImpl (coupleProgrammedPost publicRoles hash D A state steps >>= rest)).run'
        (tableWorld c s) := by
  rw [← univRoles_through_roles, coupleProgrammedPost_through,
    coupleProgrammed_roles_world aes _ (fun a w => (simulateQ worldImpl (rest a)).run' w),
    ← coupleProgrammedPost_through, univRoles_through_public]
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]

end Setup

section World

variable (Th : HashInput → HashOutput) (D : Coalition C)

private theorem coupleProgrammed_run'_of_run {α : Type} {X Y : OracleComp (unifSpec + StreamWorld HashSpec C) α}
    (w : World HashSpec C)
    (h : (simulateQ worldImpl X).run w =ᵈ (simulateQ worldImpl Y).run w) :
    (simulateQ worldImpl X).run' w =ᵈ (simulateQ worldImpl Y).run' w := by
  simp only [StateT.run'_eq, map_eq_bind_pure_comp]
  exact EvalDistEq.bind_left h _

/-- The programmed seed phase under the lazy byte oracle from the table of `Th`, with a rest on
the world of its tables, has the law of the real seed phase on the hidden hash with the
rest in the stream world. -/
private theorem coupleProgrammed_seedPhaseProgrammed_world (A : NetAdversary (StreamWorld HashSpec C) C E)
    (rest : A.State × (C.Party → Option (Tsig.Keys C)) × Bool →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool) :
    ((simulateQ HashSpec.romImpl ((seedPhaseProgrammed aes D A).run ⟨∅, ∅, ∅, [], []⟩)).run
        (baseCache Th) >>= fun z => (simulateQ worldImpl (rest z.1.1)).run' (tableWorld z.2 z.1.2)) =ᵈ
      (simulateQ worldImpl (seedPhase (hiddenHash (romHash C aes) D) D A >>= rest)).run'
        (baseCache Th, ∅) := by
  have hhash : (byteWorld (C := C) aes).emulatedHash D = hiddenHash (romHash C aes) D := rfl
  rw [coupleProgrammed_seedPhaseProgrammed_eq]
  simp only [coupleProgrammed_run_setup_bind, coupleProgrammed_run_draw, coupleProgrammed_run_get,
    coupleProgrammed_run_modify, coupleProgrammed_run_honest_coins, bind_map_left, pure_bind, bind_assoc,
    coupleProgrammed_post_world]
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ =>
    OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun _ =>
    OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ (g := fun z =>
    (simulateQ worldImpl (coupleProgrammedPost publicRoles ((byteWorld (C := C) aes).emulatedHash D) D A
      z.1.1.1 z.1.1.2.2.1 >>= rest)).run' (tableWorld z.2 z.1.2)) fun z => ?_) ?_
  · have fill := coupleProgrammed_programKeys_fill aes D
      (coupleProgrammedView (byteWorld aes) D z.1.2 z.1.1.2.1 z.1.1.2.2.2) z.1.2 z.2
      (coupleProgrammedPost publicRoles ((byteWorld (C := C) aes).emulatedHash D) D A z.1.1.1
        z.1.1.2.2.1 >>= rest)
    have fill' := EvalDistEq.bind_left fill fun r => (pure r.1 : ProbComp Bool)
    simp only [bind_assoc, bind_map_left] at fill'
    simp only [StateT.run'_eq, map_eq_bind_pure_comp, Function.comp_def]
    exact fill'
  · refine (congrArg (· =ᵈ ((simulateQ worldImpl (seedPhase (hiddenHash (romHash C aes) D) D A >>=
      rest)).run' (baseCache Th, ∅))) (coupleProgrammed_pre_world aes
        ((byteWorld (C := C) aes).emulatedHash D) D A (fun r w => (simulateQ worldImpl
          (coupleProgrammedPost publicRoles ((byteWorld (C := C) aes).emulatedHash D) D A r.1 r.2.2.1 >>=
            rest)).run' w) _ _)).mpr ?_
    rw [tableWorld_baseCache, hhash]
    refine EvalDistEq.trans ?_ (coupleProgrammed_run'_of_run _
      (coupleProgrammed_run_seedPhase_split (hiddenHash (romHash C aes) D) D A rest _)).symm
    simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
    exact EvalDistEq.rfl

/-- **`ProgrammedSeed.SeedPhaseProgrammedIsReal` holds.** -/
private theorem coupleProgrammedSeedPhaseProgrammedIsReal : ProgrammedSeed.SeedPhaseProgrammedIsReal aes Th (C := C) (E := E) :=
  fun D net rest =>
    (coupleProgrammed_seedPhaseProgrammed_world aes Th D (liftNet net) rest).prEvent_eq _

end World

section Game

variable [Field E] [Algebra Bit E]
variable (Th : HashInput → HashOutput) (K : Constants C E) (circuits : RowCircuits)
  (settings : Settings) (ceremonies : ℕ)

/-- **`SeedPhaseIsProgrammed` holds.** -/
private theorem coupleProgrammedSeedPhaseIsProgrammed :
    SeedPhaseIsProgrammed aes Th K circuits settings ceremonies :=
  coupleProgrammedSeedPhaseIsProgrammed_of_world aes Th K circuits settings ceremonies
    (coupleProgrammedSeedPhaseProgrammedIsReal aes Th)

/-- The setup failure bounds imply the joint comparison for forgery or a failed bottom tree. -/
private theorem coupleProgrammedDealtJointIsTopTrees_of_events
    (e1 : TwoOpeningsRareTargets aes Th K circuits settings ceremonies)
    (e2 : LateOpeningRareRaw aes Th K circuits settings ceremonies)
    (e3 : EarlyCellRare aes Th K circuits settings ceremonies)
    (e4 : CellsCollideRare aes Th K circuits settings ceremonies) :
    DealtJointIsTopTrees aes K circuits settings ceremonies Th :=
  coupleProgrammedDealtJointIsTopTrees aes Th K circuits settings ceremonies
    (coupleProgrammedSeedPhaseIsProgrammed aes Th K circuits settings ceremonies)
    (coupleProgrammedForgerIgnoresCorruptPairs aes K circuits settings ceremonies) e1 e2 e3 e4

/-- The setup failure bounds imply the forgery comparison after ideal seed generation. -/
theorem coupleProgrammedIdealSeedFreeForgeryIsTop_of_events
    (e1 : TwoOpeningsRareTargets aes Th K circuits settings ceremonies)
    (e2 : LateOpeningRareRaw aes Th K circuits settings ceremonies)
    (e3 : EarlyCellRare aes Th K circuits settings ceremonies)
    (e4 : CellsCollideRare aes Th K circuits settings ceremonies) :
    IdealSeedFreeForgeryIsTop aes Th K circuits settings ceremonies :=
  idealSeedFreeForgeryIsTop_of_topTrees aes K circuits settings ceremonies Th
    (coupleProgrammedDealtJointIsTopTrees_of_events aes Th K circuits settings ceremonies e1 e2 e3 e4)

end Game

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing
