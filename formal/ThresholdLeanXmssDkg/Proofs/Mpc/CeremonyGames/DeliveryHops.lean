module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.PostHops
public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.DeliveryGap

/-!
# The emulation claim on the games with the delivery

The delivery is a step that `PostLifts` and `PostCounted` allow.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E : Type}

section Steps

/-- The lift of the clear evaluation to the world with the streams is the clear evaluation with the
lifted hash. -/
theorem liftStreams_evaluate_mapHash {ι : Type} {hs : OracleSpec ι} (F : MpcFamily C)
    (h : Tsig.Hash C (OracleComp (unifSpec + hs))) (publicParam : PublicParam) (seeds : C.Term → Seed)
    (request : F.Request) :
    Dkg.liftStreams (C := C) (F.evaluate h publicParam seeds request) =
      F.evaluate (ThresholdLeanXmss.Reduction.MapMonad.mapHash
        (fun {_} oa => Dkg.liftStreams (C := C) oa) h) publicParam seeds request := by
  unfold MpcFamily.evaluate
  rw [map_eq_bind_pure_comp, liftStreams_isMonadHom.map_bind, liftStreams_clear]
  simp only [Function.comp_apply, liftStreams_isMonadHom.map_pure, map_eq_bind_pure_comp]
  rfl

variable {F : MpcFamily C} in
/-- Delivery evaluates the dealer tree with the real hash and preserves the trees in the kept
list. It therefore satisfies the conditions for the hop between runs. -/
private theorem postLifts_deliverPost {ι : Type} {hs : OracleSpec ι} {σ α : Type}
    (real : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C) :
    PostLifts (hs := hs) (C := C)
      (deliverPost (F := F) (σ := σ) (α := α) publicRoles (hiddenHash real D) D) := by
  intro s tree kept s' hkept
  refine ⟨(fun r => (deliverOutput D r kept,
      { s' with held := ⟨s'.held.keys, (tree, deliverOutput D r kept) :: s'.held.kept.tail⟩ })) <$>
    F.evaluate real.toHash (gameParam D s.held.keys) (gameSeeds D s.held.keys) tree, ?_, ?_⟩
  · rw [liftStreams_isMonadHom.map_map, liftStreams_evaluate_mapHash]
    simp [deliverPost, publicRoles, hiddenHash_toHash]
  · intro r hr
    rw [support_map] at hr
    obtain ⟨_, _, rfl⟩ := hr
    simp [hkept]

variable {F : MpcFamily C} in
/-- The clear evaluation of the dealer on the hidden hash calls no cell of the seed generation. -/
theorem evaluate_seedGenFree (aes : Aes) (D : Coalition C) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (tree : F.Request) :
    IsQueryBoundP (F.evaluate (hiddenHash (romHash C aes) D).toHash publicParam seeds tree)
      (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) 0 := by
  have lanes : ∀ x, AllQueriesSatisfy ((hiddenHash (romHash C aes) D).toHash.lanes x)
      fun t => ¬ WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C) t := fun x => by
    rw [← isQueryBoundP_zero_iff]
    simpa only [not_not] using lanes_seedGenFree aes D x
  have prf : ∀ seed x, AllQueriesSatisfy ((hiddenHash (romHash C aes) D).toHash.prf seed x)
      fun t => ¬ WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C) t := fun seed x => by
    rw [← isQueryBoundP_zero_iff]
    simpa only [not_not] using prf_seedGenFree aes D seed x
  simpa only [not_not] using (isQueryBoundP_zero_iff _ _).2
    (MpcFamily.evaluate_allQueries F _ _ lanes prf publicParam seeds tree)

/-- The delivery is a step that the count of the seed generation allows. -/
private theorem postCounted_deliverPost {F : MpcFamily C} {σ α : Type} (aes : Aes) (D : Coalition C) :
    PostCounted (C := C)
      (deliverPost (F := F) (σ := σ) (α := α) publicRoles (hiddenHash (romHash C aes) D) D) := by
  intro s tree kept s' hkept
  refine ⟨?_, fun out hout => ?_⟩
  · simp only [deliverPost, publicRoles, StateT.run_bind, StateT.run_lift, StateT.run_modify,
      StateT.run_pure, bind_assoc, pure_bind]
    exact (isQueryBoundP_bind (evaluate_seedGenFree aes D _ _ tree) fun _ _ =>
      isQueryBoundP_pure _ _ 0).mono (by omega)
  · simp only [deliverPost, publicRoles, StateT.run_bind, StateT.run_lift, StateT.run_modify,
      StateT.run_pure, bind_assoc, pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hout
    obtain ⟨_, _, rfl⟩ := hout
    simp [hkept]

end Steps

section Claims

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (F : MpcFamily C)
  (mode : ReshareMode) (sessions : ℕ)

omit [Fintype E] [DecidableEq E] in
/-- The delivered game with the emulated runs is the dealt run with the step of the delivery. -/
private theorem mpcDeliveredEmulatedGame_eq_postDealtRunFrom {ι : Type} {hs : OracleSpec ι}
    (hash : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C) {X : MpcAux hs F}
    (A : MpcAdversary hs F E X) :
    mpcDeliveredEmulatedGame hash K F mode D sessions A =
      (·.1) <$> postDealtRunFrom hash F mode D sessions A
        (deliverPost publicRoles hash D) (seedPhase hash D A.net)
        (emulatedSessionParties F hash K mode D) := by
  simp only [mpcDeliveredEmulatedGame, postDealtRunFrom, deliveredImpl_eq_postImpl, map_bind]

omit [DecidableEq E] in
/-- `mpcDeliveredEmulation` from the contract of the check and `SeedPhaseResamples`. -/
private theorem mpcDeliveredEmulation_of_seedPhase (sep : F.Separated) (Th : HashInput → HashOutput)
    (check : CheckContract (romHash C aes) K mode F.Pub)
    (phase : SeedPhaseResamples C E aes Th) :
    mpcDeliveredEmulation aes Th K F mode sessions := by
  intro _ D X A q budget
  rw [mpcDeliveredGame_eq_postGameRun, mpcDeliveredEmulatedGame_eq_postDealtRunFrom]
  exact postEmulation (sep := sep) aes Th K F mode sessions check phase D A q budget _
    (postLifts_deliverPost (romHash C aes) D) (postCounted_deliverPost aes D)

omit [DecidableEq E] in
/-- `MpcSecurityHidden` from the contract of the check, the claim on the seed generation and
`MpcCorrectnessHidden`. -/
theorem MpcSecurityHidden.of_seedPhase (sep : F.Separated) (Th : HashInput → HashOutput)
    (law : HiddenPartiesLawEq aes Th K F mode)
    (check : CheckContract (romHash C aes) K mode F.Pub)
    (phase : SeedPhaseResamples C E aes Th)
    (correct : MpcCorrectnessHidden F aes Th K mode sessions) :
    MpcSecurityHidden F aes Th K mode sessions :=
  MpcSecurityHidden.of_mpcDeliveredEmulation_correct aes Th K F mode sessions law
    (mpcDeliveredEmulation_of_seedPhase (sep := sep) aes K F mode sessions Th check phase) correct

end Claims

end ThresholdLeanXmss.Mpc
