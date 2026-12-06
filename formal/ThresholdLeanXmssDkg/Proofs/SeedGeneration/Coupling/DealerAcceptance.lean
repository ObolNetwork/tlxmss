module

public import ThresholdLeanXmssDkg.Proofs.Dealer.DeliveredStep

/-!
# Comparing the dealt and uniform dealers

The seed coupling bounds acceptance for forgery tests that make no setup call and ignore the
dealer's pair keys.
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

section Errors

/-- The count of the terms that the coalition `D` holds. -/
def knownTermCount (D : Coalition C) : ℕ := (C.terms.filter fun T => decide (KnownTo D.1 T)).length

/-- The count of the terms that the coalition `D` lacks. -/
def hiddenTermCount (D : Coalition C) : ℕ :=
  (C.terms.filter fun T => !decide (KnownTo D.1 T)).length

/-- The terms held by the coalition and the hidden terms partition all terms. -/
theorem knownTermCount_add_hiddenTermCount (D : Coalition C) :
    knownTermCount D + hiddenTermCount D = termCount C := by
  have hlength : C.terms.length = termCount C := by simp [Committee.terms, termCount]
  rw [← hlength, List.length_eq_length_filter_add (fun T => decide (KnownTo D.1 T))]
  rfl

/-- **Hidden-cell error** for replacing ideal seed generation by real seed generation. It
accounts for guesses of hidden cells and collisions among them. -/
def coupleHiddenError (D : Coalition C) (q : ℕ) : ℝ :=
  ((2 * q * (1 + hiddenTermCount D) + q * ((C.n - D.1.card) * (C.n - D.1.card - 1)) +
    (1 + termCount C + C.n ^ 2) ^ 2 : ℕ) : ℝ) / 2 ^ 257

/-- **Extraction error** for distinct logged openings of a commitment with the same header and
digest. -/
def coupleExtractError (q : ℕ) : ℝ := ((q ^ 2 : ℕ) : ℝ) / 2 ^ 257

/-- **Late-opening error** for calls or opening checks that match a corrupt sender's commitment
to an honest receiver after the commit round. -/
def coupleLateError (D : Coalition C) (q : ℕ) : ℝ :=
  ((2 * (q + C.n ^ 2) * (D.1.card * (C.n - D.1.card)) : ℕ) : ℝ) / 2 ^ 257

/-- **Early-cell error** for queries that fill a designated parameter, term or pair cell before
programming. -/
def coupleEarlyError (D : Coalition C) (q : ℕ) : ℝ :=
  ((2 * q * (1 + knownTermCount D + D.1.card * (C.n - D.1.card)) : ℕ) : ℝ) / 2 ^ 257

/-- **Conflicting-write error** for programmed entries that have the same input and different
values. -/
def coupleCollideError (D : Coalition C) (q : ℕ) : ℝ :=
  (((1 + termCount C + C.n ^ 2) ^ 2 + 2 * q * D.1.card : ℕ) : ℝ) / 2 ^ 257

end Errors

section Parts

variable [Field E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (circuits : RowCircuits)
  (settings : Settings) (ceremonies : ℕ)

variable (C) in
/-- **A test of the end of the forgery game**. A Boolean computation on the public output, the
state of the dealer at the start, the forgery and the log of the requests. -/
abbrev ForgeryTest :=
  Tsig.PublicOutput → Tsig.SignerState C → Tsig.Forgery × QueryLog (Tsig.OperatorSpec C) →
    OracleComp (unifSpec + HashSpec) Bool

/-- **The test reads no pair key of the dealer.** The dealt dealer has the zero seed at each pair of
two corrupt operators and the uniform dealer a uniform seed, so a test that reads these keys tells
the two games apart. -/
def TestIgnoresPairs (test : ForgeryTest C) : Prop :=
  ∀ out (st : Tsig.SignerState C) y (pairKeys : C.Pair → Seed),
    test out { st with dealer := { st.dealer with pairKeys := pairKeys } } y = test out st y

/-- **The test makes no setup call.** On the left side a setup call of the test reads the table of
the forger, and on the right side it reads the oracle. A forgery can carry the revealed parts, so a
test that calls the derive cell of `P` tells the two games apart. -/
def TestNoSetupCall (test : ForgeryTest C) : Prop :=
  ∀ out st y, AllQueriesSatisfy (test out st y) (NoSetupCall C)

/-- `dealtTopRest` with the test `test` at its end in the place of `Tsig.checkForgery`. -/
def dealtTopRestTest (test : ForgeryTest C) (D : Coalition C) (A : DkgForger HashSpec C E)
    (z : A.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) (table : TableState C) :
    OracleComp (unifSpec + HashSpec) Bool :=
  if HybridStarts D z then do
    let (state, keys, ok) := z
    let fresh ← liftComp (sampleSeeds (C := C)) (unifSpec + HashSpec)
    let pairs ← liftComp (samplePairKeys (C := C)) (unifSpec + HashSpec)
    let dealerTop ← Tsig.topTree (Tsig.romHash C) (gameParam D keys) (dealtSeeds D keys fresh)
    let st := dealerStartState (gameParam D keys) (dealtSeeds D keys fresh) (dealtPairs D keys pairs)
      dealerTop
    let out : Tsig.PublicOutput := ⟨⟨dealerTop.root, gameParam D keys⟩, dealerTop⟩
    let top ← dealerTree (Tsig.romHash C) (gameParam D keys) (dealtSeeds D keys fresh) .top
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
  else pure false

/-- The forgery game with the dealt dealer after the seed phase `phase`, in the world of the forger
on its own table with no log, with the test `test` at its end. -/
def dealtTopGameWith (test : ForgeryTest C) (D : Coalition C) (A : DkgForger HashSpec C E)
    (phase : OracleComp (unifSpec + StreamWorld HashSpec C)
      (A.net.State × (C.Party → Option (Tsig.Keys C)) × Bool)) :
    OracleComp (unifSpec + HashSpec) Bool :=
  (simulateQ ((byteWorld aes).streamCall false) phase).run ⟨∅, ∅, ∅, [], []⟩ >>= fun p =>
    dealtTopRestTest aes K circuits settings ceremonies test D A p.1 p.2

/-- `topForgeryGame` with the test `test` at its end in the place of `Tsig.checkForgery`. -/
def topForgeryGameTest (test : ForgeryTest C) (D : Coalition C) (B : TopForger HashSpec C) :
    OracleComp (unifSpec + HashSpec) Bool := do
  let (out, st) ← (Tsig.scheme C (Tsig.romHash C)).keyGen
  let top ← dealerTree (Tsig.romHash C) st.dealer.publicParam st.dealer.seeds .top
  let topOperators : QueryImpl (TopSessionSpec C) (GameM HashSpec C) := fun request =>
    StateT.mk fun st => liftM (topAnswer (Tsig.romHash C) D top st request)
  let run : GameM HashSpec C Tsig.Forgery := do
    let coalition ← corruptCoalition (Tsig.romHash C) D
    simulateQ (QueryImpl.ofLift (unifSpec + HashSpec) (GameM HashSpec C) +
        (staticOperators (Tsig.romHash C) + topOperators)) (B.main ⟨out.publicKey, top, coalition⟩)
  let ((forgery, _), log) ← (run.run st).run
  test out st (forgery, log)

/-- `dealtStreamRest` with the test `test` at its end in the place of `Tsig.checkForgery`. -/
def dealtStreamRestTest (test : ForgeryTest C) (D : Coalition C) (A : DkgForger HashSpec C E)
    (z : A.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) :
    OracleComp (unifSpec + StreamWorld HashSpec C) Bool :=
  if HybridStarts D z then do
    let (state, keys, ok) := z
    let fresh ← liftStreams (C := C) (liftComp (sampleSeeds (C := C)) (unifSpec + HashSpec))
    let pairs ← liftStreams (C := C) (liftComp (samplePairKeys (C := C)) (unifSpec + HashSpec))
    let dealerTop ← liftStreams (C := C)
      (Tsig.topTree (Tsig.romHash C) (gameParam D keys) (dealtSeeds D keys fresh))
    let st := dealerStartState (gameParam D keys) (dealtSeeds D keys fresh) (dealtPairs D keys pairs)
      dealerTop
    let out : Tsig.PublicOutput := ⟨⟨dealerTop.root, gameParam D keys⟩, dealerTop⟩
    let top ← liftStreams (C := C)
      (dealerTree (Tsig.romHash C) (gameParam D keys) (dealtSeeds D keys fresh) .top)
    let corrupt ← liftStreams (C := C) (((corruptCoalition (Tsig.romHash C) D).run st).run)
    let result ← (simulateQ (streamSideImpl publicCopies (writerStateImpl (dealtOperators D top)))
      (univForger C aes D K circuits settings ceremonies A state keys ok
        ⟨out.publicKey, top, corrupt.1.1⟩)).run (corrupt.1.2, corrupt.2)
    liftStreams (C := C) (test out st (result.1, result.2.2))
  else pure false

/-- `run'_dealtTopRest_tableWorld` for each test that makes no setup call. -/
theorem run'_dealtTopRestTest_tableWorld (test : ForgeryTest C) (htest : TestNoSetupCall test)
    (D : Coalition C) (A : DkgForger HashSpec C E)
    (z : A.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) (table : TableState C)
    (cache : HashSpec.QueryCache) :
    (simulateQ HashSpec.romImpl
        (dealtTopRestTest aes K circuits settings ceremonies test D A z table)).run' cache =
      (simulateQ worldImpl (dealtStreamRestTest aes K circuits settings ceremonies test D A z)).run'
        (tableWorld cache table) := by
  have hcorrupt := corruptCoalition_noSetupCall (C := C) D
  have hops := dealtOperators_noSetupCall (C := C) D
  obtain ⟨state, keys, ok⟩ := z
  unfold dealtTopRestTest dealtStreamRestTest
  split_ifs with hs
  · dsimp only
    refine run'_bind_noSetupCall _ (liftComp_noSetupCall _) table cache _ _ fun fresh c => ?_
    refine run'_bind_noSetupCall _ (liftComp_noSetupCall _) table c _ _ fun pairs c => ?_
    refine run'_bind_noSetupCall _ (topTree_noSetupCall _ _) table c _ _ fun dealerTop c => ?_
    refine run'_bind_noSetupCall _ (dealerTree_noSetupCall _ _ _) table c _ _ fun top c => ?_
    simp only [StateT.run_bind, WriterT.run_bind', bind_assoc, dealtForger_main, StateT.run'_eq,
      simulateQ_map, StateT.run_map, WriterT.run_map', bind_map_left, Prod.map_fst, Prod.map_snd,
      id]
    simp only [← StateT.run'_eq]
    refine run'_bind_noSetupCall _ (hcorrupt _) table c _ _ fun p c => ?_
    rw [run'_writer_bind (F := fun (r : Tsig.Forgery × TableState C)
      (log : QueryLog (Tsig.OperatorSpec C)) => test
      ⟨⟨dealerTop.root, gameParam D keys⟩, dealerTop⟩
      (dealerStartState (gameParam D keys) (dealtSeeds D keys fresh) (dealtPairs D keys pairs)
        dealerTop) (r.1, log))]
    exact run'_bind_tableWorld _ _
      (fun z : (Tsig.Forgery × TableState C) × (Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C)) =>
        (z.1.1, z.2))
      (fun z : (Tsig.Forgery × TableState C) × (Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C)) =>
        z.1.2) c (tableWorld c table)
      (run_tableWorld_answer (tableRelated_byteRoles aes) (writerStateImpl (dealtOperators D top))
        (hops top) (univForger C aes D K circuits settings ceremonies A state keys ok
          ⟨⟨dealerTop.root, gameParam D keys⟩, top, p.1.1⟩) table (p.1.2, p.2) c)
      (fun y : Tsig.Forgery × (Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C)) =>
        test ⟨⟨dealerTop.root, gameParam D keys⟩, dealerTop⟩
          (dealerStartState (gameParam D keys) (dealtSeeds D keys fresh) (dealtPairs D keys pairs)
            dealerTop) (y.1, y.2.2))
      (fun y : Tsig.Forgery × (Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C)) =>
        liftStreams (C := C) (test ⟨⟨dealerTop.root, gameParam D keys⟩, dealerTop⟩
          (dealerStartState (gameParam D keys) (dealtSeeds D keys fresh) (dealtPairs D keys pairs)
            dealerTop) (y.1, y.2.2)))
      (fun b c => run'_tableWorld_liftStreams _ (htest _ _ (b.1.1, b.2.2)) c b.1.2)
  · simp

/-- After each seed phase, the game with a test that makes no setup call, in the world of the
forger table, accepts as the seed phase and `dealtStreamRestTest` in the stream world. A
tool for the first hop. -/
theorem accepts_dealtTopGameWith (test : ForgeryTest C) (htest : TestNoSetupCall test)
    (D : Coalition C) (A : DkgForger HashSpec C E)
    (phase : OracleComp (unifSpec + StreamWorld HashSpec C)
      (A.net.State × (C.Party → Option (Tsig.Keys C)) × Bool)) :
    accepts (baseCache Th) (dealtTopGameWith aes K circuits settings ceremonies test D A phase) =
      streamAccepts (baseCache Th)
        (phase >>= dealtStreamRestTest aes K circuits settings ceremonies test D A) := by
  have world := run_tableWorld aes false phase ⟨∅, ∅, ∅, [], []⟩ (baseCache Th)
  rw [tableWorld_baseCache] at world
  unfold accepts dealtTopGameWith
  rw [runIn_lazyFrom_bind, streamAccepts_eq_world, simulateQ_bind, StateT.run'_eq,
    StateT.run_bind, ← world, bind_map_left]
  simp only [StateT.run'_eq, map_bind]
  congr 2
  refine bind_congr fun p => ?_
  rw [← StateT.run'_eq, run'_dealtTopRestTest_tableWorld aes K circuits settings ceremonies test
    htest, StateT.run'_eq]

/-- **The first hop, the ideal seed phase against the real seed phase**. For each test that
makes no setup call, the forgery game with the dealt dealer after the ideal seed phase
accepts at most as often as after the real seed phase on the hidden hash, up to a counted
call at a hidden cell or two derive cells with one input of which one is hidden. -/
def CoupleIdealIsReal : Prop :=
  ∀ (test : ForgeryTest C), TestNoSetupCall test →
    ∀ (D : Coalition C) (A : DkgForger HashSpec C E) (q : ℕ),
    DkgForgerHashBounded circuits settings ceremonies A q →
      accepts (baseCache Th) (dealtTopGameWith aes K circuits settings ceremonies test D A
          (seedPhaseIdeal aes D A.net)) ≤
        accepts (baseCache Th) (dealtTopGameWith aes K circuits settings ceremonies test D A
            (seedPhase (hiddenHash (romHash C aes) D) D (liftNet A.net))) +
          coupleHiddenError D q

/-- **The first hop in the stream world**. `CoupleIdealIsReal` with both games after the world
change of `accepts_dealtTopGameWith`. -/
def CoupleIdealIsRealStream : Prop :=
  ∀ (test : ForgeryTest C), TestNoSetupCall test →
    ∀ (D : Coalition C) (A : DkgForger HashSpec C E) (q : ℕ),
    DkgForgerHashBounded circuits settings ceremonies A q →
      streamAccepts (baseCache Th) (seedPhaseIdeal aes D A.net >>=
          dealtStreamRestTest aes K circuits settings ceremonies test D A) ≤
        streamAccepts (baseCache Th) (seedPhase (hiddenHash (romHash C aes) D) D (liftNet A.net) >>=
            dealtStreamRestTest aes K circuits settings ceremonies test D A) +
          coupleHiddenError D q

/-- The stream-world comparison gives the same seed-phase comparison in the dealt game. -/
theorem coupleIdealIsReal_of_stream (h : CoupleIdealIsRealStream aes Th K circuits settings ceremonies) :
    CoupleIdealIsReal aes Th K circuits settings ceremonies := by
  intro test htest D A q hq
  have hideal := accepts_dealtTopGameWith aes Th K circuits settings ceremonies test htest D A
    (seedPhaseIdeal aes D A.net)
  have hreal := accepts_dealtTopGameWith aes Th K circuits settings ceremonies test htest D A
    (seedPhase (hiddenHash (romHash C aes) D) D (liftNet A.net))
  have hstream := h test htest D A q hq
  exact hideal.trans_le (hstream.trans_eq (congrArg (· + coupleHiddenError D q) hreal.symm))

end Parts

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing
