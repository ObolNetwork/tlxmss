module

public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.MpcInstance
public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.CompleteNear

/-!
# The dealer of the family of the tree generation

The clear evaluation of `treeGen` and `dealerTree` have one law in each context, in each world that
caches `Th`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {E : Type}

section Dealer

variable (circuits : TreeGeneration.RowCircuits) (bounded : TreeGeneration.RowCircuitsBounded circuits)
  (settings : Settings) (aes : Aes) (Th : HashInput → HashOutput)

/-- After a read of `dealerTree`, the output of the clear evaluation of `treeGen` is that tree. -/
private theorem evaluate_eq_of_reads (hcomp : TreeGeneration.RowCircuitsCompute circuits (fixedHash C Th))
    (hsize : 0 < settings.batchSize) (publicParam : PublicParam) (seeds : C.Term → Seed)
    (tree : Tree) :
    ∀ w : World HashSpec C, ThCached Th w →
      ∀ p₁ ∈ support ((simulateQ worldImpl
          (TreeGeneration.dealerTree (liftedHash (C := C) aes) publicParam seeds tree)).run w),
      ∀ p₂ ∈ support ((simulateQ worldImpl
          (pure () : OracleComp (unifSpec + StreamWorld HashSpec C) Unit)).run p₁.2),
      ∀ p₃ ∈ support ((simulateQ worldImpl
          ((treeGenProgram C circuits settings.batchSize bounded).evaluate
            (liftedHash aes) publicParam seeds tree)).run p₂.2),
        p₃.1 = (fun t (_ : Unit) => t) p₁.1 p₂.1 := by
  intro w hw p₁ h₁ p₂ h₂ p₃ h₃
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at h₂
  subst h₂
  simp only [MpcFamily.evaluate, treeGenProgram, simulateQ_map, StateT.run_map, support_map,
    Set.mem_image] at h₃
  obtain ⟨⟨cs, w₃⟩, hcs, rfl⟩ := h₃
  have qT := TreeGeneration.dealerTree_allQueries (liftedHash (C := C) aes)
    (liftedHash_lanesQ aes) (liftedHash_prfQ aes) publicParam seeds tree
  have qC : AllQueriesSatisfy (Program.clear (liftedHash (C := C) aes) seeds
      (TreeGeneration.treeGen (C := C) circuits settings.batchSize publicParam tree (2 ^ LAYER_HEIGHT))
      ⟨[], none⟩) (IsWorldHash HashSpec C) :=
    allQueries_clearFrom (liftedHash (C := C) aes) (liftedHash_lanesQ aes)
      (liftedHash_prfQ aes) seeds none _ _
  have l₃ := run_support_le _ _ _ hcs
  have sT := (replays_of_allQueries qT w p₁ h₁).2.mono l₃
  have sC := (replays_of_allQueries qC _ _ hcs).2
  have hw₃ : TreeGeneration.baseCache Th ≤ w₃.1 := hw.trans ((run_support_le _ _ _ h₁).trans l₃).1
  have h := TreeGeneration.clear_output_eq_of_reads (liftedHash aes)
    (liftedHash_lanesQ aes) (liftedHash_prfQ aes) (liftedHash_lanesTh aes)
    circuits hcomp settings.batchSize hsize publicParam seeds tree hw₃ sC sT
  show cs.pub.output.getD (TreeGeneration.genOpened 0 []) = p₁.1
  rw [show cs.pub.output = some p₁.1 from h.2]
  rfl

/-- The output of the clear evaluation of `treeGen` and `dealerTree` have one law in each context,
from each world that caches `Th`. -/
theorem evaluate_lawEq_dealerTree (hcomp : TreeGeneration.RowCircuitsCompute circuits (fixedHash C Th))
    (hsize : 0 < settings.batchSize) (publicParam : PublicParam) (seeds : C.Term → Seed)
    (tree : Tree) {γ : Type} (g : TreeGeneration.GenTree → γ) :
    LawEq (ThCached (C := C) Th)
      ((treeGenProgram C circuits settings.batchSize bounded).evaluate (liftedHash aes)
          publicParam seeds tree >>= fun out => pure (g out))
      (TreeGeneration.dealerTree (liftedHash aes) publicParam seeds tree >>= fun t =>
        pure (g t)) := by
  have h := lawEq_of_reads (good := ThCached (C := C) Th)
    (TreeGeneration.dealerTree (liftedHash aes) publicParam seeds tree) (pure ())
    ((treeGenProgram C circuits settings.batchSize bounded).evaluate (liftedHash aes)
      publicParam seeds tree)
    (fun t _ => t) g
    (evaluate_eq_of_reads circuits bounded settings aes Th hcomp hsize publicParam seeds tree)
  simp only [pure_bind] at h
  exact h

/-- The dealer with the clear evaluation of `treeGen` and the dealer with `dealerTree` give each
event one probability, on the byte oracle from the table of `Th`. -/
theorem dealerSessionOutputs_treeGenProgram
    (hcomp : TreeGeneration.RowCircuitsCompute circuits (fixedHash C Th))
    (hsize : 0 < settings.batchSize) (tree : Tree)
    (q : SessionOutputs (treeGenProgram C circuits settings.batchSize bounded) → Prop) :
    Pr{let r ← dealerSessionOutputs (treeGenProgram C circuits settings.batchSize bounded) aes Th
        tree}[q r] =
      Pr{let r ← TreeGeneration.dealerCeremonyOutputs (C := C) aes Th tree}[q r] := by
  unfold dealerSessionOutputs TreeGeneration.dealerCeremonyOutputs
  rw [runIn_eq_law Th, runIn_eq_law Th]
  simp only [dealerSession, TreeGeneration.dealerCeremony, liftStreams_isMonadHom.map_bind,
    liftStreams_isMonadHom.map_pure,
    TreeGeneration.map_dealerTree liftStreams_isMonadHom]
  have step : ∀ d : Tsig.Dealer C,
      LawEq (ThCached (C := C) Th)
        (Dkg.liftStreams (C := C) ((treeGenProgram C circuits settings.batchSize bounded).evaluate
            (romHash C aes).toHash d.publicParam d.seeds tree) >>= fun out =>
          pure fun i => (some (d.keys i), some out))
        (TreeGeneration.dealerTree (liftedHash aes) d.publicParam d.seeds tree >>= fun t =>
          pure fun i => (some (d.keys i), some t)) := by
    intro d
    rw [liftStreams_evaluate]
    exact evaluate_lawEq_dealerTree circuits bounded settings aes Th hcomp hsize d.publicParam
      d.seeds tree fun out i => (some (d.keys i), some out)
  have h := LawEq.bind thCached_mono
    (LawEq.refl _ (Dkg.liftStreams (C := C) (Tsig.dealerKeyGen (romHash C aes).toHash))) step _ pure
    ((TreeGeneration.baseCache Th, ∅) : World HashSpec C) q le_rfl
  simpa only [bind_pure] using h

end Dealer

end ThresholdLeanXmss.Dkg

namespace ThresholdLeanXmss.Dkg.TreeGeneration
open ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {E : Type}

variable {E : Type} {good : World HashSpec C → Prop}

/-- The oracles of `main` with two monitors have one law in each context after the map `Φ`, when the
two monitors have one law in each context after `Φ`. -/
theorem ceremonyImpl_monitor_lawEq (up : ∀ w w', good w → w ≤ w' → good w') {ι₀ : Type}
    {hs₀ : OracleSpec ι₀}
    (Φ : ∀ {α}, OracleComp (unifSpec + hs₀) α → OracleComp (unifSpec + StreamWorld HashSpec C) α)
    (hΦ : Cslib.IsMonadHom (OracleComp (unifSpec + hs₀))
      (OracleComp (unifSpec + StreamWorld HashSpec C)) Φ)
    (hash : Hash C (OracleComp (unifSpec + hs₀))) (circuits : RowCircuits)
    (settings : Settings) (D : Coalition C) (ceremonies : ℕ)
    (program : ℕ → Tree → OracleComp (unifSpec + hs₀)
      (C.Party → PartyM hs₀ C E RealSpec GenTree))
    (monitorL monitorR : (C.Party → Option (Tsig.Keys C)) → Tree → (C.Party → Option GenTree) →
      OracleComp (unifSpec + hs₀) Bool)
    {X : AuxOracle hs₀ C} (A : CeremonyAdversary hs₀ C E X)
    (hmonitor : ∀ keys tree outputs,
      LawEq good (Φ (monitorL keys tree outputs)) (Φ (monitorR keys tree outputs)))
    (t : ((unifSpec + hs₀) + ((CeremonySpec C + X.spec) + StateSpec A.net.State)).Domain)
    (s : CeremonyState C A.net.State X.State) :
    LawEq good
      (Φ ((ceremonyImpl publicRoles hash circuits settings D ceremonies program monitorL A t).run s))
      (Φ ((ceremonyImpl publicRoles hash circuits settings D ceremonies program monitorR A t).run
        s)) := by
  rcases t with ((n | x) | ((tree | x) | (_ | state)))
  · exact LawEq.refl _ _
  · exact LawEq.refl _ _
  · show LawEq good
      (Φ ((ceremonyRequest publicRoles hash circuits settings D ceremonies program monitorL A.net
        tree).run s))
      (Φ ((ceremonyRequest publicRoles hash circuits settings D ceremonies program monitorR A.net
        tree).run s))
    unfold ceremonyRequest
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs with hlt
    · simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, hΦ.map_bind]
      refine LawEq.bind up (LawEq.refl _ _) fun parties => ?_
      refine LawEq.bind up (LawEq.refl _ _) fun p => ?_
      exact LawEq.bind up (hmonitor _ _ _) fun _ => LawEq.refl _ _
    · exact LawEq.refl _ _
  · exact LawEq.refl _ _
  · exact LawEq.refl _ _
  · exact LawEq.refl _ _

end ThresholdLeanXmss.Dkg.TreeGeneration

namespace ThresholdLeanXmss.Dkg

open ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {E : Type}

section Fault

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] (circuits : TreeGeneration.RowCircuits)
  (bounded : TreeGeneration.RowCircuitsBounded circuits) (settings : Settings) (aes : Aes)
  (Th : HashInput → HashOutput) (K : Constants C E) (ceremonies : ℕ)

omit [Fintype E] [DecidableEq E] in
/-- The runs with the monitor of the clear evaluation and with the monitor `wrongTree` have one
law in each context, in the world with the hidden streams. -/
theorem treeGenProgram_faultRuns_lawEq
    (hcomp : TreeGeneration.RowCircuitsCompute circuits (fixedHash C Th))
    (hsize : 0 < settings.batchSize) (D : Coalition C) {X : TreeGeneration.AuxOracle HashSpec C}
    (A : TreeGeneration.CeremonyAdversary HashSpec C E X) :
    LawEq (ThCached (C := C) Th)
      (TreeGeneration.ceremonyGameRun (hiddenHash (romHash C aes) D) K circuits settings D ceremonies
        A.liftStreams (wrongOutput (F := treeGenProgram C circuits settings.batchSize bounded)
          (hiddenHash (romHash C aes) D).toHash D))
      (TreeGeneration.ceremonyGameRun (hiddenHash (romHash C aes) D) K circuits settings D ceremonies
        A.liftStreams (TreeGeneration.wrongTree (hiddenHash (romHash C aes) D).toHash D).tree) := by
  unfold TreeGeneration.ceremonyGameRun
  refine LawEq.bind thCached_mono (LawEq.refl _ _) fun r => ?_
  obtain ⟨state, keys, ok⟩ := r
  dsimp only
  exact LawEq.simulateQ_run thCached_mono (fun oa => oa) isMonadHom_id _ _
    (TreeGeneration.ceremonyImpl_monitor_lawEq thCached_mono (fun oa => oa) isMonadHom_id
      _ circuits settings D ceremonies _ _ _ A.liftStreams fun keys tree outputs =>
        evaluate_lawEq_dealerTree circuits bounded settings aes Th hcomp hsize _ _ tree _)
    A.liftStreams.main _

end Fault

variable {E : Type} {good : World HashSpec C → Prop}

section Ideal

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] (circuits : TreeGeneration.RowCircuits)
  (bounded : TreeGeneration.RowCircuitsBounded circuits) (settings : Settings) (aes : Aes)
  (Th : HashInput → HashOutput) (K : Constants C E) (ceremonies : ℕ)

omit [Fintype E] [DecidableEq E] in
/-- The output of the clear evaluation of `treeGen` and `dealerTree` have one law in each
context. -/
theorem evaluate_lawEq_dealerTree'
    (hcomp : TreeGeneration.RowCircuitsCompute circuits (fixedHash C Th))
    (hsize : 0 < settings.batchSize) (publicParam : PublicParam) (seeds : C.Term → Seed)
    (tree : Tree) :
    LawEq (ThCached (C := C) Th)
      ((treeGenProgram C circuits settings.batchSize bounded).evaluate (liftedHash aes)
          publicParam seeds tree)
      (TreeGeneration.dealerTree (liftedHash aes) publicParam seeds tree) := by
  have h := evaluate_lawEq_dealerTree circuits bounded settings aes Th hcomp hsize publicParam seeds
    tree id
  simp only [id, bind_pure] at h
  exact h

omit [Fintype E] [DecidableEq E] in
/-- After the map `Φ`, the simulator of the DKG and the simulator of the family have one law in each
context, when the tree of the dealer and the clear evaluation have one law after `Φ`. -/
theorem dealerParties_lawEq {ι₀ : Type} {hs₀ : OracleSpec ι₀}
    (Φ : ∀ {α}, OracleComp (unifSpec + hs₀) α → OracleComp (unifSpec + StreamWorld HashSpec C) α)
    (hΦ : Cslib.IsMonadHom (OracleComp (unifSpec + hs₀))
      (OracleComp (unifSpec + StreamWorld HashSpec C)) Φ)
    (hash : Hash C (OracleComp (unifSpec + hs₀)))
    (hdeliver : ∀ publicParam seeds tree, LawEq (ThCached (C := C) Th)
      (Φ (TreeGeneration.dealerTree hash.toHash publicParam seeds tree))
      (Φ ((treeGenProgram C circuits settings.batchSize bounded).evaluate hash.toHash publicParam
        seeds tree)))
    (D : Coalition C) (dealer seeds : C.Term → Seed)
    (keys : C.Party → Option (Tsig.Keys C)) (session : ℕ) (tree : Tree) :
    LawEq (ThCached (C := C) Th)
      (Φ (TreeGeneration.dealerCeremonyParties hash K circuits settings D dealer seeds keys session tree))
      (Φ (dealerSessionParties (treeGenProgram C circuits settings.batchSize bounded) hash K
        settings.mode D dealer seeds keys session tree)) := by
  unfold TreeGeneration.dealerCeremonyParties dealerSessionParties
  rw [hΦ.map_bind, hΦ.map_bind]
  refine LawEq.trans (LawEq.bind thCached_mono
    (hdeliver (gameParam D keys) dealer tree) fun _ => LawEq.refl _ _) ?_
  refine LawEq.bind thCached_mono (LawEq.refl _ _) fun out => ?_
  unfold simulatedSessionParties TreeGeneration.simulatedCeremonyParties
  simp only [emulatedSessionParty_treeGenProgram]
  exact LawEq.refl _ _

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- A read with one law in each context after the map `Φ`, then a change of the state and a result,
has one law in each context after `Φ` on the states that `f` maps. -/
private theorem lawEq_lift_modify {good : World HashSpec C → Prop} (up : ∀ w w', good w → w ≤ w' → good w')
    {ι₀ : Type} {hs₀ : OracleSpec ι₀}
    (Φ : ∀ {α}, OracleComp (unifSpec + hs₀) α → OracleComp (unifSpec + StreamWorld HashSpec C) α)
    (hΦ : Cslib.IsMonadHom (OracleComp (unifSpec + hs₀))
      (OracleComp (unifSpec + StreamWorld HashSpec C)) Φ)
    {S₁ S₂ R β : Type} (f : S₁ → S₂) (X Y : OracleComp (unifSpec + hs₀) R)
    (hXY : LawEq good (Φ X) (Φ Y)) (u : R → S₁ → S₁) (u' : R → S₂ → S₂) (v : R → β)
    (σ : S₁) (hu : ∀ r, f (u r σ) = u' r (f σ)) :
    LawEq good
      (Φ (Prod.map id f <$> (StateT.lift X >>= fun r => modify (u r) >>= fun _ => pure (v r) :
        StateT S₁ (OracleComp (unifSpec + hs₀)) β).run σ))
      (Φ ((StateT.lift Y >>= fun r => modify (u' r) >>= fun _ => pure (v r) :
        StateT S₂ (OracleComp (unifSpec + hs₀)) β).run (f σ))) := by
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure, bind_assoc,
    pure_bind, map_bind, map_pure, Prod.map, id, hu, hΦ.map_bind]
  exact LawEq.bind up hXY fun _ => LawEq.refl _ _

omit K [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- Each oracle of `main` with the delivery of the clear evaluation and with the delivery of
`dealerTree` has one law in each context, on the states, when the two programs have one law in each
context. -/
theorem deliveredImpl_lawEq_treeGenProgram {ι₀ : Type} {hs₀ : OracleSpec ι₀}
    (Φ : ∀ {α}, OracleComp (unifSpec + hs₀) α → OracleComp (unifSpec + StreamWorld HashSpec C) α)
    (hΦ : Cslib.IsMonadHom (OracleComp (unifSpec + hs₀))
      (OracleComp (unifSpec + StreamWorld HashSpec C)) Φ)
    (hash : Hash C (OracleComp (unifSpec + hs₀))) (D : Coalition C)
    (hdeliver : ∀ publicParam seeds tree, LawEq (ThCached (C := C) Th)
      (Φ (TreeGeneration.dealerTree hash.toHash publicParam seeds tree))
      (Φ ((treeGenProgram C circuits settings.batchSize bounded).evaluate hash.toHash publicParam
        seeds tree)))
    (programL programR : ℕ → Tree → OracleComp (unifSpec + hs₀)
      (C.Party → PartyM hs₀ C E RealSpec TreeGeneration.GenTree))
    (hprogram : ∀ session tree, LawEq (ThCached (C := C) Th)
      (Φ (programL session tree)) (Φ (programR session tree)))
    {X : TreeGeneration.AuxOracle hs₀ C} (A : TreeGeneration.CeremonyAdversary hs₀ C E X)
    (t : ((unifSpec + hs₀) + ((TreeGeneration.CeremonySpec C + X.spec) + StateSpec A.net.State)).Domain)
    (s : TreeGeneration.CeremonyState C A.net.State X.State) :
    LawEq (ThCached (C := C) Th)
      (Φ (Prod.map id (TreeGeneration.CeremonyState.toSession (circuits := circuits)
          (size := settings.batchSize) (bounded := bounded)) <$>
        (TreeGeneration.deliveredImpl publicRoles hash circuits settings D ceremonies programL
          TreeGeneration.noBaseMonitor.tree A t).run s))
      (Φ ((deliveredImpl (F := treeGenProgram C circuits settings.batchSize bounded) publicRoles
          hash settings.mode D ceremonies programR
          (noMonitor (F := treeGenProgram C circuits settings.batchSize bounded)) A.toMpc t).run
        s.toSession)) := by
  rcases t with ((n | x) | ((tree | x) | (_ | state)))
  · have e := mpcImpl_toSession circuits bounded settings publicRoles
      hash D ceremonies programL TreeGeneration.noBaseMonitor.tree A
      (.inl (.inl n)) s
    exact LawEq.of_eq (congrArg (fun z => Φ z) e)
  · have e := mpcImpl_toSession circuits bounded settings publicRoles
      hash D ceremonies programL TreeGeneration.noBaseMonitor.tree A
      (.inl (.inr x)) s
    exact LawEq.of_eq (congrArg (fun z => Φ z) e)
  · show LawEq _
      (Φ (Prod.map id TreeGeneration.CeremonyState.toSession <$>
        (TreeGeneration.deliveredRequest publicRoles hash circuits settings D
          ceremonies programL TreeGeneration.noBaseMonitor.tree A.net tree).run s))
      (Φ ((deliveredRequest (F := treeGenProgram C circuits settings.batchSize bounded) publicRoles
          hash settings.mode D ceremonies programR
          (noMonitor (F := treeGenProgram C circuits settings.batchSize bounded)) A.net tree).run
        s.toSession))
    unfold TreeGeneration.deliveredRequest deliveredRequest
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    rw [← sessionRequest_run_toSession circuits bounded settings publicRoles
      hash D ceremonies programR
      (noMonitor (F := treeGenProgram C circuits settings.batchSize bounded)) A.net tree s,
      map_bind, bind_map_left, hΦ.map_bind, hΦ.map_bind]
    refine LawEq.bind thCached_mono
      (TreeGeneration.ceremonyImpl_lawEq thCached_mono Φ hΦ
        hash circuits settings D ceremonies programL programR
        TreeGeneration.noBaseMonitor.tree A hprogram (.inr (.inl (.inl tree))) s) fun p => ?_
    split_ifs with h₁ h₂ h₂
    · exact lawEq_lift_modify thCached_mono Φ hΦ TreeGeneration.CeremonyState.toSession _ _
        (hdeliver _ _ tree) _ _ _ p.2 fun _ => rfl
    · exact absurd h₁ h₂
    · exact absurd h₂ h₁
    · simp only [StateT.run_pure, map_pure]
      exact LawEq.refl _ _
  · have e := mpcImpl_toSession circuits bounded settings publicRoles
      hash D ceremonies programL TreeGeneration.noBaseMonitor.tree A
      (.inr (.inl (.inr x))) s
    exact LawEq.of_eq (congrArg (fun z => Φ z) e)
  · have e := mpcImpl_toSession circuits bounded settings publicRoles
      hash D ceremonies programL TreeGeneration.noBaseMonitor.tree A
      (.inr (.inr .read)) s
    exact LawEq.of_eq (congrArg (fun z => Φ z) e)
  · have e := mpcImpl_toSession circuits bounded settings publicRoles
      hash D ceremonies programL TreeGeneration.noBaseMonitor.tree A
      (.inr (.inr (.write state))) s
    exact LawEq.of_eq (congrArg (fun z => Φ z) e)

omit [Fintype E] [DecidableEq E] in
/-- The ideal process of the DKG and the ideal process of the family have one law in each context,
in the world with the hidden streams. -/
theorem treeGenProgram_idealGames_lawEq
    (hcomp : TreeGeneration.RowCircuitsCompute circuits (fixedHash C Th))
    (hsize : 0 < settings.batchSize) (D : Coalition C) {X : TreeGeneration.AuxOracle HashSpec C}
    (A : TreeGeneration.CeremonyAdversary HashSpec C E X) :
    LawEq (ThCached (C := C) Th)
      (TreeGeneration.idealCeremonyGame (hiddenHash (romHash C aes) D) K circuits settings D ceremonies
        A.liftStreams)
      (mpcIdealGame (treeGenProgram C circuits settings.batchSize bounded)
        (hiddenHash (romHash C aes) D) K settings.mode D ceremonies A.liftStreams.toMpc) := by
  unfold TreeGeneration.idealCeremonyGame mpcIdealGame
  refine LawEq.bind thCached_mono (LawEq.refl _ _) fun r => ?_
  obtain ⟨state, keys, ok⟩ := r
  dsimp only
  refine LawEq.bind thCached_mono (LawEq.refl _ _) fun fresh => ?_
  refine LawEq.bind thCached_mono (LawEq.refl _ _) fun pairs => ?_
  have hdeliver : ∀ publicParam seeds tree, LawEq (ThCached (C := C) Th)
      (TreeGeneration.dealerTree (hiddenHash (romHash C aes) D).toHash publicParam seeds tree)
      ((treeGenProgram C circuits settings.batchSize bounded).evaluate
        (hiddenHash (romHash C aes) D).toHash publicParam seeds tree) :=
    fun publicParam seeds tree β k w q hw => (evaluate_lawEq_dealerTree' circuits bounded settings
      aes Th hcomp hsize publicParam seeds tree β k w q hw).symm
  have h := LawEq.simulateQ_run_map thCached_mono (fun oa => oa)
    isMonadHom_id
    (TreeGeneration.CeremonyState.toSession (circuits := circuits) (size := settings.batchSize)
      (bounded := bounded)) _ _
    (deliveredImpl_lawEq_treeGenProgram (ceremonies := ceremonies) (Φ := fun oa => oa)
      (hΦ := isMonadHom_id)
      (hash := hiddenHash (romHash C aes) D) (D := D) (hdeliver := hdeliver)
      (hprogram := fun session tree => dealerParties_lawEq (K := K) (Φ := fun oa => oa)
        (hΦ := isMonadHom_id) (hash := hiddenHash (romHash C aes) D) (hdeliver := hdeliver)
        (D := D)
        (dealer := gameSeeds D (committed ok fun i => (keys i).map (ThresholdLeanXmss.Mpc.hiddenKeys D fresh pairs i)))
        (seeds := gameSeeds D (committed ok keys)) (keys := committed ok keys) (session := session)
        (tree := tree)) (A := A.liftStreams))
    A.liftStreams.main
    (TreeGeneration.ceremonySeedState D state (fun i => (keys i).map (ThresholdLeanXmss.Mpc.hiddenKeys D fresh pairs i))
      ok X.liftStreams.init)
  rw [show ∀ (x : OracleComp (unifSpec + StreamWorld HashSpec C)
      (Bool × TreeGeneration.CeremonyState C A.liftStreams.net.State X.liftStreams.State)),
      (·.1) <$> x = (·.1) <$> (Prod.map id (TreeGeneration.CeremonyState.toSession (circuits := circuits)
        (size := settings.batchSize) (bounded := bounded)) <$> x) from
      fun x => by rw [Functor.map_map]; rfl]
  simp only [map_eq_bind_pure_comp] at h ⊢
  exact LawEq.bind thCached_mono h fun _ => LawEq.refl _ _

omit [Fintype E] [DecidableEq E] in
/-- The ideal process of the family and the ideal process of the DKG have one probability of
acceptance, in the world with the hidden streams. -/
private theorem treeGenProgram_idealGamesAgree
    (hcomp : TreeGeneration.RowCircuitsCompute circuits (fixedHash C Th))
    (hsize : 0 < settings.batchSize) :
    TreeGenIdealGamesAgree circuits bounded settings aes Th K ceremonies := by
  intro D X A
  rw [← TreeGeneration.CeremonyAdversary.liftStreams_toMpc]
  have law_eq := treeGenProgram_idealGames_lawEq circuits bounded settings aes Th K ceremonies hcomp
    hsize D A Bool pure (TreeGeneration.baseCache Th, ∅) (fun b => b = true) (le_refl _)
  simp only [bind_pure] at law_eq
  rw [streamAccepts_eq_world, streamAccepts_eq_world]
  exact (congrArg ENNReal.toReal law_eq).symm

omit [DecidableEq E] in
/-- `DkgSecurityHidden` from `MpcSecurityHidden` at the family of the tree generation. -/
theorem dkgSecurityHidden_of_mpcSecurityHidden
    (h : ∀ bounded : TreeGeneration.RowCircuitsBounded circuits,
      MpcSecurityHidden (treeGenProgram C circuits settings.batchSize bounded) aes Th K settings.mode
        ceremonies) :
    TreeGeneration.DkgSecurityHidden aes Th K circuits settings ceremonies := by
  intro computes bounded operators size D X A q budget
  have hb := (treeGenProgram_hashBounded circuits bounded settings A ceremonies q).1 budget
  have := h bounded (treeGenProgram_separated circuits settings.batchSize bounded)
    (treeGenProgram_opensOutput circuits bounded settings Th computes size)
    operators D X.toMpc A.toMpc q hb
  rw [treeGenProgram_idealGamesAgree circuits bounded settings aes Th K ceremonies computes size D X A,
    ← TreeGeneration.CeremonyAdversary.liftStreams_toMpc, mpcGame_treeGenProgram circuits bounded settings,
    treeGenProgram_securityError_eq E circuits settings bounded] at this
  exact this

end Ideal

end ThresholdLeanXmss.Dkg
