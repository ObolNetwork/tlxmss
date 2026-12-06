module

public import ThresholdLeanXmssDkg.Proofs.Completeness.Statement
public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.ByteClaims
public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.StreamLaw

/-!
# Agreement of the byte-oracle games for tree generation

With correct bounded circuits and positive batch size, the generic and tree-specific games give
the same fault and ideal acceptance probabilities.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

variable {C : Committee} {E : Type}

section Games

variable {circuits : TreeGeneration.RowCircuits} {size : ℕ} {bounded : TreeGeneration.RowCircuitsBounded circuits}

/-- A key call of the DKG game as a key call of the family. -/
def _root_.ThresholdLeanXmss.Dkg.TreeGeneration.KeyCall.toMpc : TreeGeneration.KeyCall C → Mpc.KeyCall C
  | .prf i T x => .prf i T x
  | .mask i j x message J => .mask i j x message J

/-- The key calls of the DKG game as the key calls of the family. -/
def keyCallImpl :
    QueryImpl ((unifSpec + HashSpec) + TreeGeneration.KeySpec C)
      (OracleComp ((unifSpec + HashSpec) + KeySpec C)) := fun t =>
  match t with
  | .inl t => liftM (((unifSpec + HashSpec) + KeySpec C).query (.inl t))
  | .inr x => liftM (((unifSpec + HashSpec) + KeySpec C).query (.inr x.toMpc))

/-- The keyed oracle `Aux` of the DKG game as a keyed oracle of the family. -/
def _root_.ThresholdLeanXmss.Dkg.TreeGeneration.KeyedAux.toMpc (X : TreeGeneration.KeyedAux HashSpec C) :
    Mpc.KeyedAux HashSpec (treeGenProgram C circuits size bounded) :=
  ⟨X.Query, X.spec, X.State, X.init, fun held state x =>
    simulateQ keyCallImpl (X.answer ⟨held.publicParam, held.kept⟩ state x)⟩

/-- The translation of a keyed oracle commutes with its key calls on the held keys. -/
theorem _root_.ThresholdLeanXmss.Dkg.TreeGeneration.KeyedAux.toMpc_toAux (X : TreeGeneration.KeyedAux HashSpec C)
    (hash : Tsig.Hash C (OracleComp (unifSpec + HashSpec))) :
    (X.toMpc (circuits := circuits) (size := size) (bounded := bounded)).toAux hash =
      (X.toAux hash).toMpc := by
  simp only [Mpc.KeyedAux.toAux, TreeGeneration.KeyedAux.toAux, TreeGeneration.AuxOracle.toMpc,
    TreeGeneration.KeyedAux.toMpc]
  congr 1
  funext held state x
  refine QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => ?_) _
  rcases t with (n | x) | (⟨i, T, x⟩ | ⟨i, j, x, message, J⟩)
  all_goals simp only [keyCallImpl, TreeGeneration.KeyCall.toMpc, Mpc.keyImpl, TreeGeneration.keyImpl,
    simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query, id_map]
  all_goals rfl

end Games

section Claims

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [SampleableType E] (aes : Aes)
  (Th : HashInput → HashOutput) (K : Constants C E) (circuits : TreeGeneration.RowCircuits)
  (settings : Settings) (ceremonies : ℕ)

omit [Fintype E] [DecidableEq E] [SampleableType E] in
/-- The ideal process of the family and the ideal process of the DKG have one PRF advantage. -/
theorem streamAdvantage_idealGames_treeGenProgram
    (computes : TreeGeneration.RowCircuitsCompute circuits (fixedHash C Th))
    (bounded : TreeGeneration.RowCircuitsBounded circuits) (size : 0 < settings.batchSize)
    (D : Coalition C) {X : TreeGeneration.AuxOracle HashSpec C}
    (A : TreeGeneration.CeremonyAdversary HashSpec C E X) :
    streamAdvantage aes (romHash C aes) (TreeGeneration.baseCache Th) D
        (fun h => mpcIdealGame (treeGenProgram C circuits settings.batchSize bounded) h K
          settings.mode D ceremonies A.toMpc.liftStreams) =
      streamAdvantage aes (romHash C aes) (TreeGeneration.baseCache Th) D
        (fun h => TreeGeneration.idealCeremonyGame h K circuits settings D ceremonies A.liftStreams) := by
  rw [← TreeGeneration.CeremonyAdversary.liftStreams_toMpc]
  exact streamAdvantage_eq_of_lawEq aes (romHash C aes) (TreeGeneration.baseCache Th) D
    (good := ThCached (C := C) Th) (fun _ => le_refl _) _ _ fun β k w q hw =>
      (treeGenProgram_idealGames_lawEq circuits bounded settings aes Th K ceremonies computes size D
        A β k w q hw).symm

omit [Fintype E] [DecidableEq E] [SampleableType E] in
/-- The game of a fault of the family and the game of a wrong tree of the DKG have one PRF
advantage. -/
theorem streamAdvantage_faultGames_treeGenProgram
    (computes : TreeGeneration.RowCircuitsCompute circuits (fixedHash C Th))
    (bounded : TreeGeneration.RowCircuitsBounded circuits) (size : 0 < settings.batchSize)
    (D : Coalition C) {X : TreeGeneration.AuxOracle HashSpec C}
    (A : TreeGeneration.CeremonyAdversary HashSpec C E X) :
    streamAdvantage aes (romHash C aes) (TreeGeneration.baseCache Th) D
        (fun h => mpcFaultGame (treeGenProgram C circuits settings.batchSize bounded) h K
          settings.mode D ceremonies A.toMpc.liftStreams) =
      streamAdvantage aes (romHash C aes) (TreeGeneration.baseCache Th) D
        (fun h => TreeGeneration.ceremonyTreeGame h K circuits settings D ceremonies A.liftStreams) := by
  rw [← TreeGeneration.CeremonyAdversary.liftStreams_toMpc]
  simp only [mpcFaultGame_treeGenProgram circuits bounded settings]
  unfold TreeGeneration.ceremonyTreeGame
  refine streamAdvantage_eq_of_lawEq aes (romHash C aes) (TreeGeneration.baseCache Th) D
    (good := ThCached (C := C) Th) (fun _ => le_refl _) _ _ ?_
  simp only [map_eq_bind_pure_comp]
  exact LawEq.bind thCached_mono
    (treeGenProgram_faultRuns_lawEq circuits bounded settings aes Th K ceremonies computes size D A)
    fun _ => LawEq.refl _ _

omit [Fintype E] [DecidableEq E] [SampleableType E] in
/-- On the byte oracle, after the lift to the world with the streams, the runs with the monitor of
the clear evaluation and with the monitor `wrongTree` have one law in each context. -/
private theorem treeGenProgram_byteFaultRuns_lawEq
    (computes : TreeGeneration.RowCircuitsCompute circuits (fixedHash C Th))
    (bounded : TreeGeneration.RowCircuitsBounded circuits) (size : 0 < settings.batchSize)
    (D : Coalition C) {X : TreeGeneration.AuxOracle HashSpec C}
    (A : TreeGeneration.CeremonyAdversary HashSpec C E X) :
    LawEq (ThCached (C := C) Th)
      (Dkg.liftStreams (C := C) (TreeGeneration.ceremonyGameRun (romHash C aes) K circuits settings D
        ceremonies A (wrongOutput (F := treeGenProgram C circuits settings.batchSize bounded)
          (romHash C aes).toHash D)))
      (Dkg.liftStreams (C := C) (TreeGeneration.ceremonyGameRun (romHash C aes) K circuits settings D
        ceremonies A (TreeGeneration.wrongTree (romHash C aes).toHash D).tree)) := by
  unfold TreeGeneration.ceremonyGameRun
  rw [liftStreams_isMonadHom.map_bind, liftStreams_isMonadHom.map_bind]
  refine LawEq.bind thCached_mono (LawEq.refl _ _) fun r => ?_
  obtain ⟨state, keys, ok⟩ := r
  dsimp only
  refine LawEq.simulateQ_run thCached_mono (fun oa => Dkg.liftStreams (C := C) oa)
    liftStreams_isMonadHom _ _
    (TreeGeneration.ceremonyImpl_monitor_lawEq thCached_mono
      (fun oa => Dkg.liftStreams (C := C) oa) liftStreams_isMonadHom _ circuits settings D
      ceremonies _ _ _ A fun keys tree outputs => ?_) A.main _
  have lifted : ThresholdLeanXmss.Reduction.MapMonad.mapHash (fun {_} oa => Dkg.liftStreams (C := C) oa)
      (romHash C aes).toHash = liftedHash aes := rfl
  show LawEq _
    (Dkg.liftStreams (C := C) (wrongOutput (F := treeGenProgram C circuits settings.batchSize bounded)
      (romHash C aes).toHash D keys tree outputs))
    (Dkg.liftStreams (C := C) ((TreeGeneration.wrongTree (romHash C aes).toHash D).tree keys tree outputs))
  unfold wrongOutput TreeGeneration.wrongTree
  dsimp only
  rw [liftStreams_isMonadHom.map_bind, liftStreams_isMonadHom.map_bind,
    liftStreams_evaluate_mapHash, TreeGeneration.map_dealerTree liftStreams_isMonadHom, lifted]
  simp only [liftStreams_isMonadHom.map_pure]
  exact evaluate_lawEq_dealerTree circuits bounded settings aes Th computes size _ _ tree _

omit [Fintype E] [DecidableEq E] [SampleableType E] in
/-- On the byte oracle, the game of a fault of the family and the game of a wrong tree of the DKG
have one probability of acceptance. -/
theorem treeGenByteFaultGamesAgree
    (computes : TreeGeneration.RowCircuitsCompute circuits (fixedHash C Th))
    (bounded : TreeGeneration.RowCircuitsBounded circuits) (size : 0 < settings.batchSize)
    (D : Coalition C) {X : TreeGeneration.AuxOracle HashSpec C}
    (A : TreeGeneration.CeremonyAdversary HashSpec C E X) :
    accepts (TreeGeneration.baseCache Th)
        (mpcFaultGame (treeGenProgram C circuits settings.batchSize bounded) (romHash C aes) K
          settings.mode D ceremonies A.toMpc) =
      accepts (TreeGeneration.baseCache Th)
        (TreeGeneration.ceremonyTreeGame (romHash C aes) K circuits settings D ceremonies A) := by
  have law_eq := treeGenProgram_byteFaultRuns_lawEq aes Th K circuits settings ceremonies computes
    bounded size D A Bool (fun r => pure r.2.flag) (TreeGeneration.baseCache Th, ∅) (fun b => b = true)
    (le_refl _)
  simp only [bind_pure_comp] at law_eq
  rw [mpcFaultGame_treeGenProgram circuits bounded settings]
  unfold TreeGeneration.ceremonyTreeGame
  rw [accepts_eq_streamAccepts (C := C), accepts_eq_streamAccepts (C := C),
    streamAccepts_eq_world, streamAccepts_eq_world, liftStreams_isMonadHom.map_map,
    liftStreams_isMonadHom.map_map]
  exact congrArg ENNReal.toReal law_eq

omit [Fintype E] [DecidableEq E] [SampleableType E] in
/-- On the byte oracle, after the lift to the world with the streams, the ideal process of the DKG
and the ideal process of the family have one law in each context. -/
private theorem treeGenProgram_byteIdealGames_lawEq
    (computes : TreeGeneration.RowCircuitsCompute circuits (fixedHash C Th))
    (bounded : TreeGeneration.RowCircuitsBounded circuits) (size : 0 < settings.batchSize)
    (D : Coalition C) {X : TreeGeneration.AuxOracle HashSpec C}
    (A : TreeGeneration.CeremonyAdversary HashSpec C E X) :
    LawEq (ThCached (C := C) Th)
      (Dkg.liftStreams (C := C)
        (TreeGeneration.idealCeremonyGame (romHash C aes) K circuits settings D ceremonies A))
      (Dkg.liftStreams (C := C) (mpcIdealGame (treeGenProgram C circuits settings.batchSize bounded)
        (romHash C aes) K settings.mode D ceremonies A.toMpc)) := by
  have lifted : ThresholdLeanXmss.Reduction.MapMonad.mapHash (fun {_} oa => Dkg.liftStreams (C := C) oa)
      (romHash C aes).toHash = liftedHash aes := rfl
  have hdeliver : ∀ publicParam seeds tree, LawEq (ThCached (C := C) Th)
      (Dkg.liftStreams (C := C) (TreeGeneration.dealerTree (romHash C aes).toHash publicParam seeds tree))
      (Dkg.liftStreams (C := C) ((treeGenProgram C circuits settings.batchSize bounded).evaluate
        (romHash C aes).toHash publicParam seeds tree)) := by
    intro publicParam seeds tree
    rw [TreeGeneration.map_dealerTree liftStreams_isMonadHom, liftStreams_evaluate_mapHash, lifted]
    exact fun β k w q hw => (evaluate_lawEq_dealerTree' circuits bounded settings aes Th computes
      size publicParam seeds tree β k w q hw).symm
  unfold TreeGeneration.idealCeremonyGame mpcIdealGame
  rw [liftStreams_isMonadHom.map_bind, liftStreams_isMonadHom.map_bind]
  refine LawEq.bind thCached_mono (LawEq.refl _ _) fun r => ?_
  obtain ⟨state, keys, ok⟩ := r
  dsimp only
  rw [liftStreams_isMonadHom.map_bind, liftStreams_isMonadHom.map_bind]
  refine LawEq.bind thCached_mono (LawEq.refl _ _) fun fresh => ?_
  rw [liftStreams_isMonadHom.map_bind, liftStreams_isMonadHom.map_bind]
  refine LawEq.bind thCached_mono (LawEq.refl _ _) fun pairs => ?_
  have h := LawEq.simulateQ_run_map thCached_mono
    (fun oa => Dkg.liftStreams (C := C) oa) liftStreams_isMonadHom
    (TreeGeneration.CeremonyState.toSession (circuits := circuits) (size := settings.batchSize)
      (bounded := bounded)) _ _
    (deliveredImpl_lawEq_treeGenProgram (ceremonies := ceremonies)
      (Φ := fun oa => Dkg.liftStreams (C := C) oa) (hΦ := liftStreams_isMonadHom)
      (hash := romHash C aes) (D := D) (hdeliver := hdeliver)
      (hprogram := fun session tree => dealerParties_lawEq (K := K)
        (Φ := fun oa => Dkg.liftStreams (C := C) oa) (hΦ := liftStreams_isMonadHom)
        (hash := romHash C aes) (hdeliver := hdeliver) (D := D)
        (dealer := gameSeeds D (committed ok fun i => (keys i).map (ThresholdLeanXmss.Mpc.hiddenKeys D fresh pairs i)))
        (seeds := gameSeeds D (committed ok keys)) (keys := committed ok keys) (session := session)
        (tree := tree)) (A := A))
    A.main
    (TreeGeneration.ceremonySeedState D state (fun i => (keys i).map (ThresholdLeanXmss.Mpc.hiddenKeys D fresh pairs i))
      ok X.init)
  rw [show ∀ (x : OracleComp (unifSpec + HashSpec)
      (Bool × TreeGeneration.CeremonyState C A.net.State X.State)),
      (·.1) <$> x = (·.1) <$> (Prod.map id (TreeGeneration.CeremonyState.toSession (circuits := circuits)
        (size := settings.batchSize) (bounded := bounded)) <$> x) from
      fun x => by rw [Functor.map_map]; rfl]
  simp only [map_eq_bind_pure_comp, liftStreams_isMonadHom.map_bind] at h ⊢
  exact LawEq.bind thCached_mono h fun _ => LawEq.refl _ _

omit [Fintype E] [DecidableEq E] [SampleableType E] in
/-- On the byte oracle, the ideal process of the family and the ideal process of the DKG have one
probability of acceptance. -/
theorem treeGenByteIdealGamesAgree
    (computes : TreeGeneration.RowCircuitsCompute circuits (fixedHash C Th))
    (bounded : TreeGeneration.RowCircuitsBounded circuits) (size : 0 < settings.batchSize)
    (D : Coalition C) {X : TreeGeneration.AuxOracle HashSpec C}
    (A : TreeGeneration.CeremonyAdversary HashSpec C E X) :
    accepts (TreeGeneration.baseCache Th)
        (mpcIdealGame (treeGenProgram C circuits settings.batchSize bounded) (romHash C aes) K
          settings.mode D ceremonies A.toMpc) =
      accepts (TreeGeneration.baseCache Th)
        (TreeGeneration.idealCeremonyGame (romHash C aes) K circuits settings D ceremonies A) := by
  have law_eq := treeGenProgram_byteIdealGames_lawEq aes Th K circuits settings ceremonies computes
    bounded size D A Bool pure (TreeGeneration.baseCache Th, ∅) (fun b => b = true) (le_refl _)
  simp only [bind_pure] at law_eq
  rw [accepts_eq_streamAccepts (C := C), accepts_eq_streamAccepts (C := C),
    streamAccepts_eq_world, streamAccepts_eq_world]
  exact (congrArg ENNReal.toReal law_eq).symm

end Claims

end ThresholdLeanXmss.Dkg
