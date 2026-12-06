module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.Real

/-!
# Common prefix of the programmed and reduction games

Both games draw a uniform dealer and run the emulated seed generation through the pre-vote keys.
The continuations agree up to a discrepancy with the dealer.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.SufCma (runIn)

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys

variable {C : Committee} {E : Type}

/-- The dealer's parameter and coalition keys for the discrepancy test, with zero values for
the unused root and top tree. -/
def dealerPublic (D : Coalition C) (dealer : Tsig.Dealer C) : TopPublic C :=
  ⟨⟨⟨0, 0⟩, dealer.publicParam⟩,
    ⟨Vector.replicate _ (Vector.replicate _ (⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩)), Vector.replicate _ ⟨0, 0⟩,
      ⟨0, 0⟩⟩,
    coalitionKeys D dealer⟩

/-- The pair keys of the dealt dealer with the pair keys of `dealer` at each pair with no honest
operator and at each pair of two honest operators. -/
def dealtPairsOf (D : Coalition C) (keys : C.Party → Option (Tsig.Keys C)) (dealer : Tsig.Dealer C) :
    C.Pair → Seed :=
  fun p => if (p.1.1 ∉ D.1 ∧ p.1.2 ∉ D.1) ∨ (p.1.1 ∈ D.1 ∧ p.1.2 ∈ D.1) then dealer.pairKeys p
    else gamePairs D keys p

/-- Each honest operator has keys at a start of the hybrid. -/
private theorem hybridStarts_all {D : Coalition C} {σ : Type} {z : σ × (C.Party → Option (Tsig.Keys C)) × Bool}
    (h : HybridStarts D z) : ∀ i, i ∉ D.1 → (z.2.1 i).isSome := by
  obtain ⟨_, _, hsplit, j, hj, hjs⟩ := h
  intro i hi
  by_contra hn
  have : split D z.2.1 = true := by
    unfold split
    exact decide_eq_true ⟨j, i, hj, hi, hjs, by simpa using hn⟩
  rw [hsplit] at this
  exact Bool.false_ne_true this

/-- At a hybrid start without a discrepancy, filling the hidden seeds and the pairs outside the
corrupt-honest pairs from the dealer recovers its keys. -/
private theorem dealt_eq_of_not_misses {D : Coalition C} {dealer : Tsig.Dealer C} {σ : Type}
    {z : σ × (C.Party → Option (Tsig.Keys C)) × Bool}
    (h : ¬ SetupMisses D (dealerPublic D dealer) z.2.1) (hs : HybridStarts D z) :
    gameParam D z.2.1 = dealer.publicParam ∧ dealtSeeds D z.2.1 dealer.seeds = dealer.seeds ∧
      dealtPairsOf D z.2.1 dealer = dealer.pairKeys := by
  have hall := hybridStarts_all hs
  refine ⟨gameParam_eq_of_not_misses rfl h hs.2.2.2, funext fun T => ?_, funext fun p => ?_⟩
  · unfold dealtSeeds
    split_ifs with hT
    · exact gameSeeds_eq_of_not_misses rfl h hall T hT
    · rfl
  · unfold dealtPairsOf
    split_ifs with hp
    · rfl
    · refine gamePairs_eq_of_not_misses rfl h hall p ?_
      by_cases h1 : p.1.1 ∈ D.1 <;> by_cases h2 : p.1.2 ∈ D.1 <;> simp_all

section Game

variable [Field E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (circuits : RowCircuits)
  (settings : Settings) (ceremonies : ℕ)

/-- The dealt continuation using the supplied parameter, term seeds and pair keys after seed
generation. -/
def dealtRestWith (test : ForgeryTest C) (D : Coalition C) (A : DkgForger HashSpec C E)
    (param : PublicParam) (seeds : C.Term → Seed) (pairs : C.Pair → Seed)
    (z : A.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) (table : TableState C) :
    OracleComp (unifSpec + HashSpec) Bool := do
  let (state, keys, ok) := z
  let dealerTop ← Tsig.topTree (Tsig.romHash C) param seeds
  let st := dealerStartState param seeds pairs dealerTop
  let out : Tsig.PublicOutput := ⟨⟨dealerTop.root, param⟩, dealerTop⟩
  let top ← dealerTree (Tsig.romHash C) param seeds .top
  let topOperators : QueryImpl (TopSessionSpec C) (GameM HashSpec C) := fun request =>
    StateT.mk fun st => liftM (topAnswer (Tsig.romHash C) D top st request)
  let run : GameM HashSpec C Tsig.Forgery := do
    let coalition ← corruptCoalition (Tsig.romHash C) D
    simulateQ (QueryImpl.ofLift (unifSpec + HashSpec) (GameM HashSpec C) +
        (staticOperators (Tsig.romHash C) + topOperators))
      ((dealtForger aes K circuits settings ceremonies D A state keys ok table).main
        ⟨out.publicKey, top, coalition⟩)
  let ((forgery, _), log) ← (run.run st).run
  test out st (forgery, log)

/-- At a hybrid start the dealt continuation samples its hidden seeds and pair keys before
using the supplied dealer values. -/
theorem dealtTopRestTest_eq_with (test : ForgeryTest C) (D : Coalition C) (A : DkgForger HashSpec C E)
    (z : A.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) (table : TableState C) :
    dealtTopRestTest aes K circuits settings ceremonies test D A z table =
      if HybridStarts D z then do
        let fresh ← liftComp (sampleSeeds (C := C)) (unifSpec + HashSpec)
        let pairs ← liftComp (samplePairKeys (C := C)) (unifSpec + HashSpec)
        dealtRestWith aes K circuits settings ceremonies test D A (gameParam D z.2.1)
          (dealtSeeds D z.2.1 fresh) (dealtPairs D z.2.1 pairs) z table
      else pure false := by
  obtain ⟨state, keys, ok⟩ := z
  rfl

/-- **Common prefix** of the programmed game and the reduction. Draw a uniform dealer and run
emulated seed generation on its public values through the pre-vote keys. -/
def programmedPrefix (D : Coalition C) (A : DkgForger HashSpec C E) :
    OracleComp (unifSpec + HashSpec)
      (Tsig.Dealer C × (A.net.State × (C.Party → Option (Tsig.Keys C))) × TableState C) := do
  let publicParam ← (liftM ($ᵗ BitVec 128 : ProbComp _) : OracleComp (unifSpec + HashSpec) _)
  let seeds ← (liftM ($ᵗ (C.Term → BitVec 256) : ProbComp _) : OracleComp (unifSpec + HashSpec) _)
  let pairKeys ← (liftM ($ᵗ (C.Pair → BitVec 256) : ProbComp _) : OracleComp (unifSpec + HashSpec) _)
  let dealer : Tsig.Dealer C := ⟨Tsig.lanes2 publicParam, fun T => Tsig.lanes4 (seeds T),
    fun p => Tsig.lanes4 (pairKeys p), zeroTop⟩
  let r ← (do
    let state ← (byteWorld (C := C) aes).roles.adversary (liftNet A.net).start
    seedGenEmulation (byteWorld aes) D dealer.publicParam (coalitionKeys D dealer) (liftNet A.net)
      state).run ⟨∅, ∅, ∅, [], []⟩
  pure (dealer, r)

/-- The rest after the prefix with the vote of each honest operator on `voteParam` and, at a start
of the hybrid, the dealer of the values `values`. -/
def programmedRest (test : ForgeryTest C) (D : Coalition C) (A : DkgForger HashSpec C E)
    (voteParam : Tsig.Dealer C → Tsig.Keys C → PublicParam)
    (values : Tsig.Dealer C → (C.Party → Option (Tsig.Keys C)) →
      PublicParam × (C.Term → Seed) × (C.Pair → Seed))
    (x : Tsig.Dealer C × (A.net.State × (C.Party → Option (Tsig.Keys C))) × TableState C) :
    OracleComp (unifSpec + HashSpec) Bool := do
  let r ← (voteRound (byteWorld (C := C) aes).roles D (liftNet A.net) x.2.1.1 fun i =>
    (x.2.1.2 i).map fun k =>
      ((byteWorld (C := C) aes).emulatedHash D).voteSeed (voteParam x.1 k)).run x.2.2
  if HybridStarts D (r.1.1, x.2.1.2, r.1.2) then
    dealtRestWith aes K circuits settings ceremonies test D A (values x.1 x.2.1.2).1
      (values x.1 x.2.1.2).2.1 (values x.1 x.2.1.2).2.2 (r.1.1, x.2.1.2, r.1.2) r.2
  else pure false

/-- The dealt continuation votes on each operator's parameter and uses the sampled dealer's
values at hidden entries and pairs of corrupt operators. -/
def programmedRestLeft (test : ForgeryTest C) (D : Coalition C) (A : DkgForger HashSpec C E) :=
  programmedRest aes K circuits settings ceremonies test D A (fun _ k => k.publicParam)
    fun dealer keys => (gameParam D keys, dealtSeeds D keys dealer.seeds, dealtPairsOf D keys dealer)

/-- The reduction continuation votes on the dealer's parameter and uses that dealer. -/
def programmedRestRight (test : ForgeryTest C) (D : Coalition C) (A : DkgForger HashSpec C E) :=
  programmedRest aes K circuits settings ceremonies test D A (fun dealer _ => dealer.publicParam)
    fun dealer _ => (dealer.publicParam, dealer.seeds, dealer.pairKeys)

/-- The miss before the vote at the output of the prefix. -/
def PrefixMisses (D : Coalition C) {σ : Type}
    (x : Tsig.Dealer C × (σ × (C.Party → Option (Tsig.Keys C))) × TableState C) : Prop :=
  SetupMisses D (dealerPublic D x.1) x.2.1.2

/-- **With no miss before the vote the two rests are one computation.** -/
private theorem programmedRest_eq_of_not_misses (test : ForgeryTest C) (D : Coalition C)
    (A : DkgForger HashSpec C E)
    (x : Tsig.Dealer C × (A.net.State × (C.Party → Option (Tsig.Keys C))) × TableState C)
    (h : ¬ PrefixMisses D x) :
    programmedRestLeft aes K circuits settings ceremonies test D A x =
      programmedRestRight aes K circuits settings ceremonies test D A x := by
  obtain ⟨dealer, ⟨state, keys⟩, table⟩ := x
  unfold programmedRestLeft programmedRestRight programmedRest
  have hvote := vote_own_eq_dealer (byteWorld (C := C) aes).roles D (liftNet A.net) state
    ((byteWorld (C := C) aes).emulatedHash D) (dealerPublic D dealer) keys h
  dsimp only at hvote ⊢
  rw [hvote]
  refine bind_congr fun r => ?_
  split_ifs with hs
  · obtain ⟨hparam, hseeds, hpairs⟩ := dealt_eq_of_not_misses (z := (r.1.1, keys, r.1.2)) h hs
    simp only at hparam hseeds hpairs
    rw [hparam, hseeds, hpairs]
  · rfl

/-- **The two games after the prefix differ by at most the miss before the vote.** -/
private theorem accepts_programmedRest_le (test : ForgeryTest C) (D : Coalition C)
    (A : DkgForger HashSpec C E) :
    accepts (baseCache Th) (programmedPrefix aes D A >>=
        programmedRestLeft aes K circuits settings ceremonies test D A) ≤
      accepts (baseCache Th) (programmedPrefix aes D A >>=
          programmedRestRight aes K circuits settings ceremonies test D A) +
        (Pr{let x ← runIn (lazyFrom (baseCache Th)) (programmedPrefix aes D A)}[
          PrefixMisses D x]).toReal :=
  accepts_bind_le_add_of_eq (baseCache Th) _ _ _ _ fun x hx =>
    programmedRest_eq_of_not_misses aes K circuits settings ceremonies test D A x hx

/-- The programmed continuation votes on each operator's parameter and samples fresh hidden
values for the dealt game. -/
def programmedRestDealt (test : ForgeryTest C) (D : Coalition C) (A : DkgForger HashSpec C E)
    (x : Tsig.Dealer C × (A.net.State × (C.Party → Option (Tsig.Keys C))) × TableState C) :
    OracleComp (unifSpec + HashSpec) Bool := do
  let r ← (voteRound (byteWorld (C := C) aes).roles D (liftNet A.net) x.2.1.1 fun i =>
    (x.2.1.2 i).map fun k =>
      ((byteWorld (C := C) aes).emulatedHash D).voteSeed k.publicParam).run x.2.2
  dealtTopRestTest aes K circuits settings ceremonies test D A (r.1.1, x.2.1.2, r.1.2) r.2

/-- The programmed game is the prefix and the rest with the fresh hidden values. -/
private theorem dealtTopGameProgrammed_eq (test : ForgeryTest C) (D : Coalition C)
    (A : DkgForger HashSpec C E) :
    dealtTopGameProgrammed aes K circuits settings ceremonies test D A =
      programmedPrefix aes D A >>= programmedRestDealt aes K circuits settings ceremonies test D A := by
  unfold dealtTopGameProgrammed seedPhaseProgrammed programmedPrefix programmedRestDealt
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind]
  refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
  conv_rhs => erw [bind_assoc, bind_assoc]
  refine bind_congr fun _ => ?_
  refine bind_congr fun _ => ?_
  conv_rhs => erw [pure_bind]
  dsimp only
  exact bind_congr fun _ => rfl

/-- **Replacement of fresh hidden values**. After the common prefix, using the sampled dealer's
hidden values and corrupt pair keys gives at least the acceptance of the continuation with
fresh hidden values and zero corrupt pair keys. -/
def PrefixedFreshIsDrawn : Prop :=
  ∀ (test : ForgeryTest C), TestIgnoresPairs test → TestIgnoresLoggedPairs test →
    ∀ (D : Coalition C) (A : DkgForger HashSpec C E),
    accepts (baseCache Th) (programmedPrefix aes D A >>=
        programmedRestDealt aes K circuits settings ceremonies test D A) ≤
      accepts (baseCache Th) (programmedPrefix aes D A >>=
        programmedRestLeft aes K circuits settings ceremonies test D A)

/-- **Programmed game with a common prefix**. The prefix and dealt continuation with the
sampled dealer's hidden values and corrupt pair keys bound acceptance in the programmed
game. -/
def ProgrammedIsPrefixed : Prop :=
  ∀ (test : ForgeryTest C), TestIgnoresPairs test → TestIgnoresLoggedPairs test →
    ∀ (D : Coalition C) (A : DkgForger HashSpec C E),
    accepts (baseCache Th) (dealtTopGameProgrammed aes K circuits settings ceremonies test D A) ≤
      accepts (baseCache Th) (programmedPrefix aes D A >>=
        programmedRestLeft aes K circuits settings ceremonies test D A)

/-- **The prefix and the right rest is the game at `dkgReductionTop`**. The key generation, the
top tree, the corruption and the bottom trees of the dealer move before the emulated setup.
The miss of the prefix is the miss before the vote of `topForgeryGameRaw`. -/
def PrefixedIsTop : Prop :=
  ∀ (test : ForgeryTest C), ∀ (D : Coalition C) (A : DkgForger HashSpec C E),
    accepts (baseCache Th) (programmedPrefix aes D A >>=
        programmedRestRight aes K circuits settings ceremonies test D A) ≤
      accepts (baseCache Th) (topForgeryGameTest test D
        (dkgReductionTop D K circuits settings ceremonies aes A)) ∧
    (Pr{let x ← runIn (lazyFrom (baseCache Th)) (programmedPrefix aes D A)}[
        PrefixMisses D x]).toReal ≤
      accepts (baseCache Th)
        ((fun z => z.2.2) <$> topForgeryGameRaw aes K circuits settings ceremonies D A)

/-- Replacing the fresh hidden values by the sampled dealer's values gives the programmed game
comparison with the common prefix. -/
theorem programmedIsPrefixed_of_fresh
    (h : PrefixedFreshIsDrawn aes Th K circuits settings ceremonies) :
    ProgrammedIsPrefixed aes Th K circuits settings ceremonies := by
  intro test hpairs hlog D A
  rw [dealtTopGameProgrammed_eq]
  exact h test hpairs hlog D A

/-- `ProgrammedIsTopUpTo` from its two exact steps and the identical rests with no miss. -/
private theorem programmedIsTopUpTo_of_prefix
    (left : ProgrammedIsPrefixed aes Th K circuits settings ceremonies)
    (right : PrefixedIsTop aes Th K circuits settings ceremonies) :
    ProgrammedIsTopUpTo aes Th K circuits settings ceremonies := by
  intro test hpairs hlog D A
  have h1 := left test hpairs hlog D A
  have h2 := accepts_programmedRest_le aes Th K circuits settings ceremonies test D A
  obtain ⟨h3, h4⟩ := right test D A
  linarith

/-- The second hop up to the miss before the vote from its three exact steps. -/
theorem coupleRealIsTopUpToRaw_of_steps
    (lazy : SeedPhaseIsProgrammed aes Th K circuits settings ceremonies)
    (left : ProgrammedIsPrefixed aes Th K circuits settings ceremonies)
    (right : PrefixedIsTop aes Th K circuits settings ceremonies) :
    CoupleRealIsTopUpToRaw aes Th K circuits settings ceremonies :=
  coupleRealIsTopUpToRaw_of_programmed aes Th K circuits settings ceremonies lazy
    (programmedIsTopUpTo_of_prefix aes Th K circuits settings ceremonies left right)

end Game

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing
