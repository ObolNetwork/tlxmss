module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.IdealCount

/-!
# Programming the seed outputs before the vote

The simulator in Theorem 2 of Goyal and Song programs the seed outputs. The game compares the
programmed dealer with the dealt keys up to a pre-vote discrepancy.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys

variable {C : Committee} {E : Type}

/-- The answer `answer` of the request `request` with each pair key of a corruption answer set to
the zero seed. -/
def forgetPairKeys : (request : Tsig.Request C) → Tsig.OperatorSpec C request →
    Tsig.OperatorSpec C request
  | .corrupt _, answer =>
      (answer : Option (Tsig.Keys C)).map fun k => { k with pairKey := fun _ => zeroSeed }
  | _, answer => answer

/-- **Test independent of logged pair keys**. Setting each pair key in a corruption answer to
the zero seed preserves the result of the test. -/
def TestIgnoresLoggedPairs (test : ForgeryTest C) : Prop :=
  ∀ out (st : Tsig.SignerState C) (forgery : Tsig.Forgery) (log : QueryLog (Tsig.OperatorSpec C)),
    test out st (forgery, log.map fun e => ⟨e.1, forgetPairKeys e.1 e.2⟩) = test out st (forgery, log)

/-- The released operators of a log read no pair key. -/
private theorem signersAt_forgetPairKeys (log : QueryLog (Tsig.OperatorSpec C)) (leafIndex : LeafIndex)
    (message : Message) :
    Tsig.signersAt (log.map fun e => ⟨e.1, forgetPairKeys e.1 e.2⟩) leafIndex message =
      Tsig.signersAt log leafIndex message := by
  have hf : ((fun entry => Tsig.signerOf leafIndex message entry.1 entry.2) ∘
      fun e : (t : Tsig.Request C) × Tsig.OperatorSpec C t =>
        (⟨e.1, forgetPairKeys e.1 e.2⟩ : (t : Tsig.Request C) × Tsig.OperatorSpec C t)) =
      fun entry => Tsig.signerOf leafIndex message entry.1 entry.2 := by
    funext e
    obtain ⟨request, answer⟩ := e
    cases request with
    | corrupt i => cases answer <;> rfl
    | tree b => rfl
    | round1 i J leafIndex' message' => rfl
    | round2 i J leafIndex' message' parts => rfl
  unfold Tsig.signersAt
  rw [List.filterMap_map, hf]

/-- The check of a forgery reads no pair key of the log. -/
private theorem checkForgery_forgetPairKeys (out : Tsig.PublicOutput) (st : Tsig.SignerState C)
    (forgery : Tsig.Forgery) (log : QueryLog (Tsig.OperatorSpec C)) :
    Tsig.checkForgery (Tsig.scheme C (Tsig.romHash C)) out st
        (forgery, log.map fun e => ⟨e.1, forgetPairKeys e.1 e.2⟩) =
      Tsig.checkForgery (Tsig.scheme C (Tsig.romHash C)) out st (forgery, log) := by
  unfold Tsig.checkForgery
  simp only [signersAt_forgetPairKeys]

private theorem jointTest_ignoresLoggedPairs : TestIgnoresLoggedPairs (jointTest C) :=
  fun out st forgery log => by
    unfold jointTest
    rw [checkForgery_forgetPairKeys]

/-- Votes that agree at each honest operator give the same vote round. -/
private theorem voteRound_congr {ι : Type} {hs : OracleSpec ι} {m : Type → Type} [Monad m]
    (Ro : Roles hs m) (D : Coalition C) (A : NetAdversary hs C E) (state : A.State)
    (v v' : C.Party → Option (OracleComp (unifSpec + hs) Seed)) (h : ∀ j, j ∉ D.1 → v j = v' j) :
    voteRound Ro D A state v = voteRound Ro D A state v' := by
  unfold voteRound
  congr 2
  funext j
  by_cases hj : j ∈ D.1
  · cases v j <;> cases v' j <;> simp [hj]
  · rw [h j hj]

/-- When honest keys agree with the dealer before the vote, voting on the local parameter gives
the same result as voting on the dealer's parameter. -/
theorem vote_own_eq_dealer {ι : Type} {hs : OracleSpec ι} {m : Type → Type} [Monad m]
    (Ro : Roles hs m) (D : Coalition C) (A : NetAdversary hs C E) (state : A.State)
    (hash : Hash C (OracleComp (unifSpec + hs))) (pub : TopPublic C)
    (keys : C.Party → Option (Tsig.Keys C)) (h : ¬ SetupMisses D pub keys) :
    voteRound Ro D A state (fun i => (keys i).map fun k => hash.voteSeed k.publicParam) =
      voteRound Ro D A state (fun i => (keys i).map fun _ => hash.voteSeed pub.publicKey.publicParam) := by
  refine voteRound_congr Ro D A state _ _ fun j hj => ?_
  cases hk : keys j with
  | none => rfl
  | some k =>
    have hp : k.publicParam = pub.publicKey.publicParam :=
      not_not.1 fun hne => h ⟨j, k, hj, hk, Or.inl hne⟩
    simp [hp]

/-- In the absence of a discrepancy, each honest operator with keys agrees with the dealer on
the public parameter and the term seeds and pair keys it shares with the coalition. -/
private theorem of_not_setupMisses {D : Coalition C} {pub : TopPublic C}
    {keys : C.Party → Option (Tsig.Keys C)} (h : ¬ SetupMisses D pub keys) {i : C.Party}
    {k : Tsig.Keys C} (hi : i ∉ D.1) (hk : keys i = some k) :
    k.publicParam = pub.publicKey.publicParam ∧ ∀ j ∈ D.1,
      (∀ T, i ∈ C.holders T → j ∈ C.holders T → (pub.coalition j).map (·.seed T) = some (k.seed T)) ∧
        (pub.coalition j).map (·.pairKey i) = some (k.pairKey j) :=
  ⟨not_not.1 fun hne => h ⟨i, k, hi, hk, Or.inl hne⟩, fun j hj =>
    ⟨fun T hiT hjT => not_not.1 fun hne => h ⟨i, k, hi, hk, Or.inr ⟨j, hj, Or.inl ⟨T, hiT, hjT, hne⟩⟩⟩,
      not_not.1 fun hne => h ⟨i, k, hi, hk, Or.inr ⟨j, hj, Or.inr hne⟩⟩⟩⟩

section Agree

variable {D : Coalition C} {dealer : Tsig.Dealer C} {pub : TopPublic C}
  {keys : C.Party → Option (Tsig.Keys C)}

/-- **With no miss the dealt parameter is the parameter of the dealer**, when an honest operator
has keys. -/
theorem gameParam_eq_of_not_misses (hparam : pub.publicKey.publicParam = dealer.publicParam)
    (h : ¬ SetupMisses D pub keys) (hsome : ∃ i, i ∉ D.1 ∧ (keys i).isSome) :
    gameParam D keys = dealer.publicParam := by
  unfold gameParam
  cases hf : C.parties.find? (fun i => decide (i ∉ D.1 ∧ (keys i).isSome)) with
  | none =>
    obtain ⟨i, hi, hk⟩ := hsome
    rw [List.find?_eq_none] at hf
    exact absurd (by simp [hi, hk]) (hf i (List.mem_finRange i))
  | some i =>
    have hp := List.find?_some hf
    simp only [decide_eq_true_eq] at hp
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hp.2
    simp only [hk, Option.map_some, Option.getD_some]
    exact (of_not_setupMisses h hp.1 hk).1.trans hparam

/-- **With no miss the dealt seed of a term that the coalition holds is the seed of the dealer**,
when each honest operator has keys. -/
theorem gameSeeds_eq_of_not_misses (hcoal : pub.coalition = coalitionKeys D dealer)
    (h : ¬ SetupMisses D pub keys) (hall : ∀ i, i ∉ D.1 → (keys i).isSome) (T : C.Term)
    (hT : KnownTo D.1 T) : gameSeeds D keys T = dealer.seeds T := by
  obtain ⟨j, hj, hjT⟩ := hT
  unfold gameSeeds
  cases hf : C.parties.find? (fun i => decide (i ∈ C.holders T ∧ i ∉ D.1 ∧ (keys i).isSome)) with
  | none =>
    obtain ⟨i, hi, hiT⟩ := Mpc.exists_honest_holder D T
    rw [List.find?_eq_none] at hf
    exact absurd (by simp [hi, hiT, hall i hi]) (hf i (List.mem_finRange i))
  | some i =>
    have hp := List.find?_some hf
    simp only [decide_eq_true_eq] at hp
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hp.2.2
    have hseed := ((of_not_setupMisses h hp.2.1 hk).2 j hj).1 T hp.1 hjT
    simp only [hcoal, coalitionKeys, hj, ↓reduceIte, Option.map_some, Option.some.injEq,
      Tsig.Dealer.keys, hjT] at hseed
    simp only [hk, Option.map_some, Option.getD_some]
    exact hseed.symm

/-- **With no miss the dealt pair key of a corrupt operator and an honest operator is the pair key
of the dealer**, when each honest operator has keys. -/
theorem gamePairs_eq_of_not_misses (hcoal : pub.coalition = coalitionKeys D dealer)
    (h : ¬ SetupMisses D pub keys) (hall : ∀ i, i ∉ D.1 → (keys i).isSome) (p : C.Pair)
    (hp : (p.1.1 ∉ D.1 ∧ p.1.2 ∈ D.1) ∨ (p.1.1 ∈ D.1 ∧ p.1.2 ∉ D.1)) :
    gamePairs D keys p = dealer.pairKeys p := by
  have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
  have hpair : ∀ {i j : C.Party}, i ∉ D.1 → j ∈ D.1 → ∀ k, keys i = some k →
      k.pairKey j = if hji : i = j then ⟨0, 0, 0, 0⟩ else dealer.pairKeys (C.pairOf j i (Ne.symm hji)) := by
    intro i j hi hj k hk
    have hkey := ((of_not_setupMisses h hi hk).2 j hj).2
    simp only [hcoal, coalitionKeys, hj, ↓reduceIte, Option.map_some, Option.some.injEq,
      Tsig.Dealer.keys] at hkey
    exact hkey.symm
  have hfwd : C.pairOf p.1.1 p.1.2 hne = p := by
    unfold Committee.pairOf
    simp [p.2]
  have hbwd : C.pairOf p.1.2 p.1.1 (Ne.symm hne) = p := by
    unfold Committee.pairOf
    simp [not_lt.2 (le_of_lt p.2)]
  unfold gamePairs
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (hall _ h1)
    simp only [h1, not_false_eq_true, hk, Option.isSome_some, and_self, ↓reduceIte,
      Option.map_some, Option.getD_some]
    rw [hpair h1 h2 k hk]
    simp only [hne, ↓reduceDIte, hbwd]
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (hall _ h2)
    simp only [h1, not_true_eq_false, false_and, ↓reduceIte, hk, Option.map_some,
      Option.getD_some]
    rw [hpair h2 h1 k hk]
    simp only [Ne.symm hne, ↓reduceDIte, hfwd]

end Agree

section Emulation

variable (aes : Aes) (D : Coalition C)

/-- `forgerSetupTopFlags` with the keys of the emulated seed generation before the vote as a third
output. -/
def forgerSetupTopRaw (A : NetAdversary (StreamWorld HashSpec C) C E) (pub : TopPublic C)
    (bottom : Fin (2 ^ LAYER_HEIGHT) → Option (Tsig.BottomTree × Digest)) :
    SetupM C (((Dealt C × (C.Term → Seed) × (C.Party → Option (Tsig.Keys C)) ×
      CeremonyState C A.State Unit) × Bool × Bool × Bool) × (C.Party → Option (Tsig.Keys C))) := do
  let data : Dealt C := ⟨pub.coalition, bottom, pub.top, fun _ => ⟨0, 0⟩⟩
  let state ← (byteWorld (C := C) aes).roles.adversary A.start
  let (state, keys, flags) ← seedGenEmulationFlags aes D pub.publicKey.publicParam pub.coalition A
    state
  let (state, ok) ← voteRound (byteWorld (C := C) aes).roles D A state fun i =>
    (keys i).map fun _ => ((byteWorld (C := C) aes).emulatedHash D).voteSeed pub.publicKey.publicParam
  let held := committed ok keys
  pure (((data, gameSeeds D held, held, ceremonySeedState D state keys ok ()), flags), keys)

private theorem forgerSetupTopRaw_fst (A : NetAdversary (StreamWorld HashSpec C) C E) (pub : TopPublic C)
    (bottom : Fin (2 ^ LAYER_HEIGHT) → Option (Tsig.BottomTree × Digest)) :
    Prod.fst <$> forgerSetupTopRaw aes D A pub bottom = forgerSetupTopFlags aes D A pub bottom := by
  unfold forgerSetupTopRaw forgerSetupTopFlags
  simp only [map_bind, map_pure]

end Emulation

section Game

variable [Field E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (circuits : RowCircuits)
  (settings : Settings) (ceremonies : ℕ)

/-- The main of `dkgReductionTop` with the four flags of its emulated setup and the miss of the keys
before the vote. -/
def dkgReductionTopRawMain (D : Coalition C) (A : DkgForger HashSpec C E) (pub : TopPublic C) :
    OracleComp (TopForgerSpec C) (Tsig.Forgery × CoupleFlags × Bool) := (do
  let bottom ← liftTable (treePhase (C := C))
  let (((data, seeds, keys, s), twoOpenings, early, collide), raw) ←
    liftTable (liftSetup (forgerSetupTopRaw aes D (liftNet A.net) pub bottom))
  let forgery ← (simulateQ (forgerTopImpl (byteWorld aes) D K circuits settings ceremonies data seeds
    keys A) A.main).run' s
  pure (forgery, CoupleFlags.mk (decide (SetupMisses D pub keys)) twoOpenings early collide,
    decide (SetupMisses D pub raw))).run' ⟨∅, ∅, ∅, [], []⟩

private theorem dkgReductionTopRawMain_flags (D : Coalition C) (A : DkgForger HashSpec C E)
    (pub : TopPublic C) :
    (fun z => (z.1, z.2.1)) <$> dkgReductionTopRawMain aes K circuits settings ceremonies D A pub =
      dkgReductionTopFlagsMain aes K circuits settings ceremonies D A pub := by
  unfold dkgReductionTopRawMain dkgReductionTopFlagsMain
  rw [map_run'_eq]
  simp only [map_bind, map_pure]
  refine congrArg (fun x => StateT.run' x _) (bind_congr fun bottom => ?_)
  rw [← forgerSetupTopRaw_fst, liftTable_liftSetup_map, bind_map_left]

/-- **Forgery game with a pre-vote discrepancy flag**. In addition to the usual setup flags,
record whether the emulated seed keys disagree with the dealer before the vote. -/
def topForgeryGameRaw (D : Coalition C) (A : DkgForger HashSpec C E) :
    OracleComp (unifSpec + HashSpec) (Bool × CoupleFlags × Bool) := do
  let (out, st) ← (Tsig.scheme C (Tsig.romHash C)).keyGen
  let top ← dealerTree (Tsig.romHash C) st.dealer.publicParam st.dealer.seeds .top
  let topOperators : QueryImpl (TopSessionSpec C) (GameM HashSpec C) := fun request =>
    StateT.mk fun st => liftM (topAnswer (Tsig.romHash C) D top st request)
  let run : GameM HashSpec C (Tsig.Forgery × CoupleFlags × Bool) := do
    let coalition ← corruptCoalition (Tsig.romHash C) D
    simulateQ (QueryImpl.ofLift (unifSpec + HashSpec) (GameM HashSpec C) +
        (staticOperators (Tsig.romHash C) + topOperators))
      (dkgReductionTopRawMain aes K circuits settings ceremonies D A
        ⟨out.publicKey, top, coalition⟩)
  let ((result, _), log) ← (run.run st).run
  let accepted ← Tsig.checkForgery (Tsig.scheme C (Tsig.romHash C)) out st (result.1, log)
  pure (accepted, result.2)

/-- Projecting out the extra pre-vote observation recovers the forgery game with setup flags. -/
theorem topForgeryGameRaw_flags (D : Coalition C) (A : DkgForger HashSpec C E) :
    (fun z => (z.1, z.2.1)) <$> topForgeryGameRaw aes K circuits settings ceremonies D A =
      topForgeryGameFlags aes K circuits settings ceremonies D A := by
  unfold topForgeryGameRaw topForgeryGameFlags
  simp only [map_bind, map_pure]
  refine bind_congr fun x => bind_congr fun top => ?_
  simp only [← dkgReductionTopRawMain_flags aes K circuits settings ceremonies D A, simulateQ_map]
  rw [run_bind_map_gameM, bind_map_left]

/-- **Pre-vote game comparison**. For tests that avoid setup calls and pair keys, acceptance in
the dealt game exceeds acceptance at `dkgReductionTop` by at most the pre-vote discrepancy
probability. -/
def CoupleRealIsTopUpToRaw : Prop :=
  ∀ (test : ForgeryTest C), TestNoSetupCall test → TestIgnoresPairs test →
    TestIgnoresLoggedPairs test → ∀ (D : Coalition C) (A : DkgForger HashSpec C E) (q : ℕ),
      DkgForgerHashBounded circuits settings ceremonies A q →
        accepts (baseCache Th) (dealtTopGameWith aes K circuits settings ceremonies test D A
            (seedPhase (hiddenHash (romHash C aes) D) D (liftNet A.net))) ≤
          accepts (baseCache Th) (topForgeryGameTest test D
              (dkgReductionTop D K circuits settings ceremonies aes A)) +
            accepts (baseCache Th)
              ((fun z => z.2.2) <$> topForgeryGameRaw aes K circuits settings ceremonies D A)

/-- **Seed generation with a programmed dealer**. The simulator draws uniform dealer values and
writes them after the commit round. Each honest operator then votes on its own parameter. -/
def seedPhaseProgrammed (D : Coalition C) (A : NetAdversary (StreamWorld HashSpec C) C E) :
    SetupM C (A.State × (C.Party → Option (Tsig.Keys C)) × Bool) := do
  let publicParam ← StateT.lift (liftM ($ᵗ BitVec 128 : ProbComp _) : OracleComp SetupSpec _)
  let seeds ← StateT.lift (liftM ($ᵗ (C.Term → BitVec 256) : ProbComp _) : OracleComp SetupSpec _)
  let pairKeys ← StateT.lift (liftM ($ᵗ (C.Pair → BitVec 256) : ProbComp _) : OracleComp SetupSpec _)
  let dealer : Tsig.Dealer C := ⟨Tsig.lanes2 publicParam, fun T => Tsig.lanes4 (seeds T),
    fun p => Tsig.lanes4 (pairKeys p), zeroTop⟩
  let state ← (byteWorld (C := C) aes).roles.adversary A.start
  let (state, keys) ← seedGenEmulation (byteWorld aes) D dealer.publicParam (coalitionKeys D dealer)
    A state
  let (state, ok) ← voteRound (byteWorld (C := C) aes).roles D A state fun i =>
    (keys i).map fun k => ((byteWorld (C := C) aes).emulatedHash D).voteSeed k.publicParam
  pure (state, keys, ok)

/-- The forgery game with the dealt dealer after the seed phase with the programmed dealer. -/
def dealtTopGameProgrammed (test : ForgeryTest C) (D : Coalition C) (A : DkgForger HashSpec C E) :
    OracleComp (unifSpec + HashSpec) Bool :=
  (seedPhaseProgrammed aes D (liftNet A.net)).run ⟨∅, ∅, ∅, [], []⟩ >>= fun p =>
    dealtTopRestTest aes K circuits settings ceremonies test D A p.1 p.2

/-- **Equivalence of real and programmed seed generation**. For tests without setup calls,
substituting the programmed phase preserves acceptance in the dealt forgery game. -/
def SeedPhaseIsProgrammed : Prop :=
  ∀ (test : ForgeryTest C), TestNoSetupCall test → ∀ (D : Coalition C) (A : DkgForger HashSpec C E),
    accepts (baseCache Th) (dealtTopGameWith aes K circuits settings ceremonies test D A
        (seedPhase (hiddenHash (romHash C aes) D) D (liftNet A.net))) =
      accepts (baseCache Th) (dealtTopGameProgrammed aes K circuits settings ceremonies test D A)

/-- **Programmed game comparison**. For tests that ignore pair keys in the dealer and the log,
a pre-vote discrepancy bounds the excess acceptance over the game at `dkgReductionTop`. -/
def ProgrammedIsTopUpTo : Prop :=
  ∀ (test : ForgeryTest C), TestIgnoresPairs test → TestIgnoresLoggedPairs test →
    ∀ (D : Coalition C) (A : DkgForger HashSpec C E),
    accepts (baseCache Th) (dealtTopGameProgrammed aes K circuits settings ceremonies test D A) ≤
      accepts (baseCache Th) (topForgeryGameTest test D
          (dkgReductionTop D K circuits settings ceremonies aes A)) +
        accepts (baseCache Th)
          ((fun z => z.2.2) <$> topForgeryGameRaw aes K circuits settings ceremonies D A)

/-- The second hop up to the miss before the vote from its two steps. -/
theorem coupleRealIsTopUpToRaw_of_programmed
    (lazy : SeedPhaseIsProgrammed aes Th K circuits settings ceremonies)
    (upTo : ProgrammedIsTopUpTo aes Th K circuits settings ceremonies) :
    CoupleRealIsTopUpToRaw aes Th K circuits settings ceremonies := by
  intro test hcalls hpairs hlog D A q _
  rw [lazy test hcalls D A]
  exact upTo test hpairs hlog D A

/-- **Pre-vote discrepancy bound** after excluding ambiguous openings, early cells and
conflicting writes. -/
def LateOpeningRareRaw : Prop :=
  ∀ (D : Coalition C) (A : DkgForger HashSpec C E) (q : ℕ),
    DkgForgerHashBounded circuits settings ceremonies A q →
      accepts (baseCache Th)
          ((fun z => z.2.2 && !z.2.1.twoOpenings && !z.2.1.early && !z.2.1.collide) <$>
            topForgeryGameRaw aes K circuits settings ceremonies D A) ≤
        coupleLateError D q

/-- **Dealt game comparison for tests independent of logged pair keys**. The additional
hypothesis `TestIgnoresLoggedPairs` permits replacing the coalition's pair keys in
corruption answers. -/
def DealtTestIsTopLogged : Prop :=
  ∀ (test : ForgeryTest C), TestNoSetupCall test → TestIgnoresPairs test →
    TestIgnoresLoggedPairs test → ∀ (D : Coalition C) (A : DkgForger HashSpec C E) (q : ℕ),
      DkgForgerHashBounded circuits settings ceremonies A q →
        accepts (baseCache Th) (dealtTopGameWith aes K circuits settings ceremonies test D A
            (seedPhaseIdeal aes D A.net)) ≤
          accepts (baseCache Th) (topForgeryGameTest test D
              (dkgReductionTop D K circuits settings ceremonies aes A)) +
            seedCouplingError C q

/-- `DealtJointIsTopTrees` from its form for each test that reads no pair key. -/
theorem dealtJointIsTopTrees_of_logged
    (h : DealtTestIsTopLogged aes Th K circuits settings ceremonies) :
    DealtJointIsTopTrees aes K circuits settings ceremonies Th := by
  intro D A q hq
  have h1 := dealtJointIsTest aes Th K circuits settings ceremonies D A
  have h2 := h (jointTest C) jointTest_noSetupCall jointTest_ignoresPairs
    jointTest_ignoresLoggedPairs D A q hq
  rw [accepts_topForgeryGameTest_joint] at h2
  linarith

end Game

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing
