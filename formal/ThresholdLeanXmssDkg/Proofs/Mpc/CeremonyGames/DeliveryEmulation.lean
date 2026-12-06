module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.MainOracleRelation
public import ThresholdLeanXmssDkg.Proofs.Mpc.Law

/-!
# The emulation of the delivered games

The delivered game with the emulated runs is the ideal process, in the world with the hidden
streams.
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

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {E : Type}

/-! ## The delivered game with the emulated runs -/

/-- The ceremony game with the emulated runs and the delivery of the tree of the dealer. It is
`mpcIdealGame` with the emulated run of `treeGen` in place of the simulator. -/
def mpcDeliveredEmulatedGame {ι : Type} {hs : OracleSpec ι}
    (hash : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E] (K : Constants C E)
    (F : MpcFamily C) (mode : ReshareMode) (D : Coalition C) (sessions : ℕ)
    {X : MpcAux hs F} (A : MpcAdversary hs F E X) : OracleComp (unifSpec + hs) Bool := do
  let (state, keys, ok) ← seedPhase hash D A.net
  let fresh ← liftComp (sampleSeeds (C := C)) (unifSpec + hs)
  let pairs ← liftComp (samplePairKeys (C := C)) (unifSpec + hs)
  let dealt : C.Party → Option (Tsig.Keys C) := fun i => (keys i).map (hiddenKeys D fresh pairs i)
  (·.1) <$> (simulateQ (deliveredImpl publicRoles hash mode D sessions
    (emulatedSessionParties F hash K mode D
      (gameSeeds D (committed ok dealt)) (gameSeeds D (committed ok keys)) (committed ok keys))
    noMonitor A) A.main).run (seedGenState (F := F) D state dealt ok X.init)

/-! ## The delivered emulated game is the ideal process -/

section Walk

variable {good : World HashSpec C → Prop}

/-- The oracles of `main` with two programs of the sessions have one law in each context, when
the two programs have one law in each context. -/
private theorem mpcImpl_lawEq (up : ∀ w w', good w → w ≤ w' → good w') {ι₀ : Type}
    {hs₀ : OracleSpec ι₀}
    (Φ : ∀ {α}, OracleComp (unifSpec + hs₀) α → OracleComp (unifSpec + StreamWorld HashSpec C) α)
    (hΦ : Cslib.IsMonadHom (OracleComp (unifSpec + hs₀))
      (OracleComp (unifSpec + StreamWorld HashSpec C)) Φ)
    (hash : Hash C (OracleComp (unifSpec + hs₀))) (F : MpcFamily C) (mode : ReshareMode)
    (D : Coalition C) (sessions : ℕ)
    (progL progR : ℕ → F.Request → OracleComp (unifSpec + hs₀) (C.Party → PartyM hs₀ C E RealSpec F.Out))
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + hs₀) Bool)
    {X : MpcAux hs₀ F} (A : MpcAdversary hs₀ F E X)
    (hprog : ∀ session request, LawEq good (Φ (progL session request)) (Φ (progR session request)))
    (t : ((unifSpec + hs₀) + ((SessionSpec F + X.spec) + StateSpec A.net.State)).Domain)
    (s : SessionState F A.net.State X.State) :
    LawEq good
      (Φ ((mpcImpl publicRoles hash mode D sessions progL monitor A t).run s))
      (Φ ((mpcImpl publicRoles hash mode D sessions progR monitor A t).run s)) := by
  rcases t with ((n | x) | ((request | x) | (_ | state)))
  · exact LawEq.refl _ _
  · exact LawEq.refl _ _
  · show LawEq good
      (Φ ((sessionRequest publicRoles hash mode D sessions progL monitor A.net request).run s))
      (Φ ((sessionRequest publicRoles hash mode D sessions progR monitor A.net request).run s))
    unfold sessionRequest
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs with hlt
    · simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, hΦ.map_bind]
      exact LawEq.bind up (hprog _ _) fun _ => LawEq.refl _ _
    · exact LawEq.refl _ _
  · exact LawEq.refl _ _
  · exact LawEq.refl _ _
  · exact LawEq.refl _ _

/-- The oracles of `main` with the delivery and two programs of the sessions have one law in
each context, when the two programs have one law in each context. -/
private theorem deliveredImpl_lawEq (up : ∀ w w', good w → w ≤ w' → good w') {ι₀ : Type}
    {hs₀ : OracleSpec ι₀}
    (Φ : ∀ {α}, OracleComp (unifSpec + hs₀) α → OracleComp (unifSpec + StreamWorld HashSpec C) α)
    (hΦ : Cslib.IsMonadHom (OracleComp (unifSpec + hs₀))
      (OracleComp (unifSpec + StreamWorld HashSpec C)) Φ)
    (hash : Hash C (OracleComp (unifSpec + hs₀))) (F : MpcFamily C) (mode : ReshareMode)
    (D : Coalition C) (sessions : ℕ)
    (progL progR : ℕ → F.Request → OracleComp (unifSpec + hs₀) (C.Party → PartyM hs₀ C E RealSpec F.Out))
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + hs₀) Bool)
    {X : MpcAux hs₀ F} (A : MpcAdversary hs₀ F E X)
    (hprog : ∀ session tree, LawEq good (Φ (progL session tree)) (Φ (progR session tree)))
    (t : ((unifSpec + hs₀) + ((SessionSpec F + X.spec) + StateSpec A.net.State)).Domain)
    (s : SessionState F A.net.State X.State) :
    LawEq good
      (Φ ((deliveredImpl publicRoles hash mode D sessions progL monitor A t).run s))
      (Φ ((deliveredImpl publicRoles hash mode D sessions progR monitor A t).run s)) := by
  have other := mpcImpl_lawEq up Φ hΦ hash F mode D sessions progL progR monitor A
    hprog
  rcases t with ((n | x) | ((tree | x) | (_ | state)))
  · exact other _ s
  · exact other _ s
  · show LawEq good
      (Φ ((deliveredRequest publicRoles hash mode D sessions progL monitor A.net
        tree).run s))
      (Φ ((deliveredRequest publicRoles hash mode D sessions progR monitor A.net
        tree).run s))
    unfold deliveredRequest
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    rw [hΦ.map_bind, hΦ.map_bind]
    exact LawEq.bind up (other (.inr (.inl (.inl tree))) s) fun _ => LawEq.refl _ _
  · exact other _ s
  · exact other _ s
  · exact other _ s

variable [Field E] [Algebra Bit E]

/-- In the world with the hidden streams, an emulated session and the dealer with the simulator
have one law in each context. -/
def HiddenPartiesLawEq (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E)
    (F : MpcFamily C) (mode : ReshareMode) : Prop :=
  ∀ (D : Coalition C) (dealer seeds : C.Term → Seed) (keys : C.Party → Option (Tsig.Keys C))
    (session : ℕ) (request : F.Request),
    LawEq (ThCached (C := C) Th)
      (emulatedSessionParties F (hiddenHash (romHash C aes) D) K mode D dealer seeds keys session
        request)
      (dealerSessionParties F (hiddenHash (romHash C aes) D) K mode D dealer seeds keys session
        request)

/-- The delivered game with the emulated runs and the ideal process have equal acceptance in the
world with the hidden streams, for each adversary of that world. -/
private theorem streamAccepts_deliveredEmulated_eq_ideal {Th : HashInput → HashOutput} (aes : Aes)
    (K : Constants C E) (F : MpcFamily C) (mode : ReshareMode) (sessions : ℕ)
    (law : HiddenPartiesLawEq aes Th K F mode) (D : Coalition C) {X : MpcAux (StreamWorld HashSpec C) F}
    (A : MpcAdversary (StreamWorld HashSpec C) F E X) :
    streamAccepts (baseCache Th)
        (mpcDeliveredEmulatedGame (hiddenHash (romHash C aes) D) K F mode D
          sessions A) =
      streamAccepts (baseCache Th)
        (mpcIdealGame F (hiddenHash (romHash C aes) D) K mode D sessions A) := by
  have key : LawEq (ThCached (C := C) Th)
      (mpcDeliveredEmulatedGame (hiddenHash (romHash C aes) D) K F mode D
        sessions A)
      (mpcIdealGame F (hiddenHash (romHash C aes) D) K mode D sessions A) := by
    unfold mpcDeliveredEmulatedGame mpcIdealGame
    refine LawEq.bind thCached_mono (LawEq.refl _ _) fun r => ?_
    obtain ⟨state, keys, ok⟩ := r
    dsimp only
    refine LawEq.bind thCached_mono (LawEq.refl _ _) fun fresh => ?_
    refine LawEq.bind thCached_mono (LawEq.refl _ _) fun pairs => ?_
    rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
    refine LawEq.bind_left ?_ _
    exact LawEq.simulateQ_run thCached_mono (fun oa => oa) isMonadHom_id _ _
      (deliveredImpl_lawEq thCached_mono (fun oa => oa) isMonadHom_id
        (hiddenHash (romHash C aes) D) F mode D sessions _ _ _ A
        fun session request => law D _ _ _ session request) A.main _
  have law_eq := key Bool pure (baseCache Th, ∅) (fun b => b = true) (le_refl _)
  simp only [bind_pure] at law_eq
  rw [streamAccepts_eq_world, streamAccepts_eq_world]
  exact congrArg ENNReal.toReal law_eq

end Walk

/-! ## The delivered form of the emulation claim -/

section Claims

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (F : MpcFamily C)
  (mode : ReshareMode) (sessions : ℕ)

/-- The delivered real and emulated games differ in acceptance by at most the fixed emulation
error. -/
def mpcDeliveredEmulation : Prop :=
  C.n ≤ 32 → ∀ (D : Coalition C) (X : MpcAux HashSpec F) (A : MpcAdversary HashSpec F E X) (q : ℕ),
      MpcHashBounded mode sessions A q →
        |streamAccepts (baseCache Th)
            (mpcDeliveredGame F (hiddenHash (romHash C aes) D) K mode D sessions
              A.liftStreams) -
          streamAccepts (baseCache Th)
            (mpcDeliveredEmulatedGame (hiddenHash (romHash C aes) D) K F mode D
              sessions A.liftStreams)| ≤
          mpcEmulationError F E sessions q

omit [DecidableEq E] in
/-- The delivered emulated game has the same acceptance probability as the ideal process. -/
private theorem mpcDeliveredIdeal_of_mpcDeliveredEmulation (law : HiddenPartiesLawEq aes Th K F mode)
    (emulation : mpcDeliveredEmulation aes Th K F mode sessions) :
    MpcDeliveredIdeal aes Th K F mode sessions := by
  intro operators D X A q budget
  rw [← streamAccepts_deliveredEmulated_eq_ideal aes K F mode sessions law D
    A.liftStreams]
  exact emulation operators D X A q budget

omit [DecidableEq E] in
/-- `MpcSecurityHidden` from the gap of the delivery, the delivered form of `mpcEmulationHidden` and
`MpcCorrectnessHidden`. -/
theorem MpcSecurityHidden.of_mpcDeliveredEmulation (law : HiddenPartiesLawEq aes Th K F mode)
    (gap : MpcDeliveryGap aes Th K F mode sessions)
    (emulation : mpcDeliveredEmulation aes Th K F mode sessions)
    (correct : MpcCorrectnessHidden F aes Th K mode sessions) :
    MpcSecurityHidden F aes Th K mode sessions :=
  MpcSecurityHidden.of_parts aes Th K F mode sessions gap
    (mpcDeliveredIdeal_of_mpcDeliveredEmulation aes Th K F mode sessions law emulation)
    correct

end Claims

end ThresholdLeanXmss.Mpc
