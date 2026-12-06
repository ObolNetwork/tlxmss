module

public import ThresholdLeanXmssDkg.Proofs.Dealer.HybridStart

/-!
# Lifting the signing oracle into the stream world

Key evaluation, signing and the forgery test commute with the lift, so the signing oracle on
lifted lanes agrees with the lifted oracle.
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

variable {C : Committee} {ι : Type} {hs : OracleSpec ι}

private theorem liftKeyed_isMonadHom :
    Cslib.IsMonadHom (KeyM hs C) (KeyM (StreamWorld hs C) C) (@liftKeyed C ι hs) :=
  simulateQ_isMonadHom _

private theorem liftKeyed_lift {α : Type} (oa : OracleComp (unifSpec + hs) α) :
    liftKeyed (KeyM.lift (C := C) oa) = KeyM.lift (Dkg.liftStreams (C := C) oa) := by
  unfold liftKeyed KeyM.lift Dkg.liftStreams
  rw [liftComp_def, liftComp_def, QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => rfl),
    QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => rfl)]
  congr 1
  funext t
  rcases t with n | x <;> rfl

private theorem liftKeyed_liftM_query (k : KeyCall C) :
    liftKeyed (liftM (((unifSpec + hs) + KeySpec C).query (.inr k)) : KeyM hs C _) =
      (liftM (((unifSpec + StreamWorld hs C) + KeySpec C).query (.inr k)) :
        KeyM (StreamWorld hs C) C _) := by
  simp [liftKeyed]

private theorem liftKeyed_keyPrf (i : C.Party) (T : C.Term) (x : Tsig.Point) :
    liftKeyed (keyPrf (hs := hs) i T x) = keyPrf i T x :=
  liftKeyed_liftM_query _

private theorem liftKeyed_keyF (D : Coalition C) (pub : HeldPublic C) (x : Tsig.Point) :
    liftKeyed (keyF (hs := hs) D pub x) = keyF D pub x := by
  simp only [keyF, liftKeyed_isMonadHom.map_bind, liftKeyed_isMonadHom.map_listMapM,
    liftKeyed_isMonadHom.map_pure, Function.comp_def]
  congr 2
  funext T
  split
  · exact liftKeyed_keyPrf _ _ _
  · exact liftKeyed_isMonadHom.map_pure _

private theorem liftKeyed_keyedEval (i : C.Party) (J : C.Quorum) (x : Tsig.Point) (message : Message) :
    liftKeyed (keyedEval (hs := hs) i J x message) = keyedEval i J x message := by
  simp only [keyedEval, liftKeyed_isMonadHom.map_bind, liftKeyed_isMonadHom.map_listMapM,
    liftKeyed_isMonadHom.map_pure, Function.comp_def]
  congr 1

private theorem mapHash_publicStepHash (lanes : Array UInt64 → OracleComp (unifSpec + hs) Lanes4) :
    mapHash (@liftKeyed C ι hs) (publicStepHash lanes) =
      publicStepHash fun x => Dkg.liftStreams (C := C) (lanes x) := by
  simp only [mapHash, publicStepHash, liftKeyed_lift, liftKeyed_isMonadHom.map_pure]

private theorem map_verifyWith {m n : Type → Type} [Monad m] [Monad n] {F : ∀ {α}, m α → n α}
    (hF : Cslib.IsMonadHom m n F) (lanes : Array UInt64 → m Lanes4) (pk : PublicKey)
    (message : Message) (signature : Signature) :
    F (verifyWith lanes pk message signature) =
      verifyWith (fun x => F (lanes x)) pk message signature := by
  unfold verifyWith
  rw [hF.map_bind, map_layerRoot hF]
  refine bind_congr fun r => ?_
  rcases r with _ | r
  · exact hF.map_pure _
  · dsimp only
    rw [hF.map_bind, map_layerRoot hF]
    refine bind_congr fun r' => ?_
    rcases r' with _ | r' <;> exact hF.map_pure _

section Signing

variable (lanes : Array UInt64 → OracleComp (unifSpec + hs) Lanes4) (D : Coalition C)

private theorem liftKeyed_signBottomOnce (pub : HeldPublic C) (st : SignState C) (b : Fin (2 ^ LAYER_HEIGHT)) :
    liftKeyed (signBottomOnce lanes D pub st b) =
      signBottomOnce (fun x => Dkg.liftStreams (C := C) (lanes x)) D pub st b := by
  unfold signBottomOnce
  rcases htree : st.trees b with _ | tree
  · rcases hp : heldParam D pub with _ | publicParam <;>
      rcases ht : heldTree D pub .top with _ | top <;>
      rcases hb : heldTree D pub (.bottom b) with _ | gen
    all_goals try exact liftKeyed_isMonadHom.map_pure _
    dsimp only
    rw [liftKeyed_isMonadHom.map_bind, map_topSignFrom liftKeyed_isMonadHom]
    have hA : (fun x => liftKeyed (KeyM.lift (C := C) (lanes x))) =
        fun x => KeyM.lift (Dkg.liftStreams (C := C) (lanes x)) := funext fun x => liftKeyed_lift _
    have hB : (fun x => liftKeyed (keyF (hs := hs) D pub x)) = keyF D pub :=
      funext fun x => liftKeyed_keyF D pub x
    rw [hA, hB]
    refine bind_congr fun signature => ?_
    rcases signature with _ | ⟨randomizer, chainValues⟩
    · simp only [pure_bind, liftKeyed_isMonadHom.map_pure]
    · simp only [liftKeyed_isMonadHom.map_bind, liftKeyed_isMonadHom.map_pure, liftKeyed_keyF,
        map_treePath liftKeyed_isMonadHom, mapHash_publicStepHash]
  · exact liftKeyed_isMonadHom.map_pure _

private theorem liftKeyed_keyedRound2 (i : C.Party) (J : C.Quorum) (publicParam : PublicParam) (c : Digest)
    (leafIndex : LeafIndex) (message : Message) (parts : C.Party → Digest) :
    liftKeyed (keyedRound2 lanes i J publicParam c leafIndex message parts) =
      keyedRound2 (fun x => Dkg.liftStreams (C := C) (lanes x)) i J publicParam c leafIndex message
        parts := by
  simp only [keyedRound2, liftKeyed_isMonadHom.map_bind, liftKeyed_keyedEval]
  refine bind_congr fun own => ?_
  rw [map_signCodeword liftKeyed_isMonadHom, mapHash_publicStepHash]
  refine bind_congr fun found => ?_
  rcases found with _ | ⟨_, x⟩
  · exact liftKeyed_isMonadHom.map_pure _
  · simp only [liftKeyed_isMonadHom.map_bind, liftKeyed_isMonadHom.map_pure,
      map_ofFnInOrder liftKeyed_isMonadHom]
    congr 1
    refine congrArg (ofFnInOrder V) (funext fun l => ?_)
    split_ifs
    · simp only [map_eq_bind_pure_comp, liftKeyed_isMonadHom.map_bind, liftKeyed_isMonadHom.map_pure,
        liftKeyed_keyedEval, Function.comp_def]
    · exact liftKeyed_isMonadHom.map_pure _

private theorem liftKeyed_signRequestAnswer (pub : HeldPublic C) (st : SignState C)
    (request : Tsig.Request C) :
    liftKeyed (signRequestAnswer lanes D pub st request) =
      signRequestAnswer (fun x => Dkg.liftStreams (C := C) (lanes x)) D pub st request := by
  cases request with
  | corrupt i => exact liftKeyed_isMonadHom.map_pure _
  | tree b => exact liftKeyed_signBottomOnce lanes D pub st b
  | round1 i J leafIndex message =>
    simp only [signRequestAnswer]
    split_ifs
    · exact liftKeyed_isMonadHom.map_pure _
    · simp only [liftKeyed_isMonadHom.map_bind, liftKeyed_isMonadHom.map_pure, liftKeyed_keyedEval]
  | round2 i J leafIndex message parts =>
    simp only [signRequestAnswer]
    split_ifs
    · exact liftKeyed_isMonadHom.map_pure _
    · rcases hp : pub.publicParam i with _ | publicParam
      · exact liftKeyed_isMonadHom.map_pure _
      · simp only [liftKeyed_isMonadHom.map_bind, liftKeyed_signBottomOnce]
        refine bind_congr fun r => ?_
        rcases r with ⟨_ | ⟨tree, _⟩, st'⟩
        · exact liftKeyed_isMonadHom.map_pure _
        · simp only [liftKeyed_isMonadHom.map_bind, liftKeyed_isMonadHom.map_pure,
            liftKeyed_keyedRound2]

private theorem liftKeyed_topRequestAnswer (pub : HeldPublic C) (st : SignState C)
    (request : TopRequest C) :
    liftKeyed (topRequestAnswer lanes D pub st request) =
      topRequestAnswer (fun x => Dkg.liftStreams (C := C) (lanes x)) D pub st request := by
  cases request with
  | round1 i J b =>
    simp only [topRequestAnswer]
    split_ifs
    · exact liftKeyed_isMonadHom.map_pure _
    · simp only [liftKeyed_isMonadHom.map_bind, liftKeyed_signBottomOnce]
      refine bind_congr fun r => ?_
      rcases r with ⟨_ | ⟨tree, _⟩, st'⟩
      · exact liftKeyed_isMonadHom.map_pure _
      · simp only [liftKeyed_isMonadHom.map_bind, liftKeyed_isMonadHom.map_pure,
          liftKeyed_keyedEval]
  | round2 i J b parts =>
    simp only [topRequestAnswer]
    split_ifs
    · exact liftKeyed_isMonadHom.map_pure _
    · rcases hp : pub.publicParam i with _ | publicParam <;>
        rcases ht : heldTree D pub .top with _ | top
      all_goals try exact liftKeyed_isMonadHom.map_pure _
      simp only [liftKeyed_isMonadHom.map_bind, liftKeyed_signBottomOnce]
      refine bind_congr fun r => ?_
      rcases r with ⟨_ | ⟨tree, _⟩, st'⟩
      · exact liftKeyed_isMonadHom.map_pure _
      · simp only [liftKeyed_isMonadHom.map_bind, liftKeyed_isMonadHom.map_pure,
          map_topSignRound2 liftKeyed_isMonadHom, mapHash_publicStepHash, liftKeyed_keyedEval,
          map_topCodeword liftKeyed_isMonadHom]

private theorem liftKeyed_signTest (pub : HeldPublic C) (st : SignState C) (forgery : Tsig.Forgery) :
    liftKeyed (signTest lanes D pub st forgery) =
      signTest (fun x => Dkg.liftStreams (C := C) (lanes x)) D pub st forgery := by
  have hA : (fun x => liftKeyed (KeyM.lift (C := C) (lanes x))) =
      fun x => KeyM.lift (Dkg.liftStreams (C := C) (lanes x)) := funext fun x => liftKeyed_lift _
  unfold signTest
  rcases hp : heldParam D pub with _ | publicParam <;> rcases ht : heldTree D pub .top with _ | top
  all_goals try exact liftKeyed_isMonadHom.map_pure _
  dsimp only
  rw [liftKeyed_isMonadHom.map_bind, liftKeyed_lift, map_verifyWith liftStreams_isMonadHom]
  refine bind_congr fun verified => ?_
  split_ifs
  · exact liftKeyed_isMonadHom.map_pure _
  · rw [liftKeyed_isMonadHom.map_bind, liftKeyed_signBottomOnce]
    refine bind_congr fun r => ?_
    rcases r with ⟨_ | ⟨tree, _⟩, st'⟩
    · exact liftKeyed_isMonadHom.map_pure _
    · dsimp only
      have hP : (fun publicParam address suffix => liftKeyed
          (prfFrom (fun x => KeyM.lift (C := C) (lanes x)) (keyF D pub) publicParam address suffix)) =
          prfFrom (fun x => KeyM.lift (Dkg.liftStreams (C := C) (lanes x))) (keyF D pub) := by
        funext publicParam address suffix
        rw [map_prfFrom liftKeyed_isMonadHom, hA]
        exact congrArg (fun prf => prfFrom _ prf publicParam address suffix)
          (funext fun x => liftKeyed_keyF D pub x)
      rw [liftKeyed_isMonadHom.map_bind, map_otsSign liftKeyed_isMonadHom, hA, hP]
      refine bind_congr fun ots => ?_
      rcases ots with _ | ⟨randomizer, chainValues⟩
      · exact liftKeyed_isMonadHom.map_pure _
      · dsimp only
        rw [liftKeyed_isMonadHom.map_bind, map_treePath liftKeyed_isMonadHom, mapHash_publicStepHash]
        exact bind_congr fun path => liftKeyed_isMonadHom.map_pure _

/-- Each answer of `signAux` on the lifted lanes is the lift of its answer. -/
private theorem signAux_answer_liftKeyed (pub : HeldPublic C) (st : SignState C) (x : SignQuery C) :
    liftKeyed ((signAux lanes D).answer pub st x) =
      (signAux (fun y => Dkg.liftStreams (C := C) (lanes y)) D).answer pub st x := by
  cases x with
  | request r =>
    simp only [signAux]
    rw [liftKeyed_isMonadHom.map_bind, liftKeyed_signRequestAnswer]
    refine bind_congr fun r' => ?_
    rcases r' with ⟨answer, st'⟩
    exact liftKeyed_isMonadHom.map_pure _
  | top r => exact liftKeyed_topRequestAnswer lanes D pub st r
  | test forgery =>
    simp only [signAux]
    rw [liftKeyed_isMonadHom.map_bind, liftKeyed_signTest]
    exact bind_congr fun win => liftKeyed_isMonadHom.map_pure _

end Signing

/-- `SignAuxLiftsStreams` holds for each coalition. -/
theorem signAuxLiftsStreams (aes : Aes) (D : Coalition C) : SignAuxLiftsStreams aes D :=
  fun pub st x => (signAux_answer_liftKeyed (romHash C aes).toHash.lanes D pub st x).symm

section Goal

variable {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (circuits : RowCircuits)
  (settings : Settings) (ceremonies : ℕ)

omit [Fintype E] [DecidableEq E] in
/-- Lifting the signing oracle transfers the forgery bound for the hybrid forger to the ideal
process. -/
theorem idealSeedFreeForgeryIsTop_of_hybridIsTop
    (hybrid : IdealSeedFreeHybridIsTop aes Th K circuits settings ceremonies) :
    IdealSeedFreeForgeryIsTop aes Th K circuits settings ceremonies :=
  idealSeedFreeForgeryIsTop_of_hybrid aes Th K circuits settings ceremonies
    (signAuxLiftsStreams aes) hybrid

end Goal

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing
