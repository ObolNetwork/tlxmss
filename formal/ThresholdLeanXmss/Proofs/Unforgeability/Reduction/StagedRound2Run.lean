module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedRunCommon
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.ProgramFacts
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SeedLaneCouplingSigner

/-!
# The runs of the parts of a round 2 under the answers

- `leftRun_commitment` and `leftRun_search` evaluate the commitment and the search of `D` on the
  left side. Each of their hash calls has lane 3 zero, so it has no tag and goes to the record.
- `rightRun_commitmentR` and `rightRun_find` evaluate the commitment and a new `find` of `R`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.StagedCoupling.Round2Proof

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput)
open LeanXmssStaged (PublicKeyA StateA RequestA AnswerA schemeA answerA)
open ThresholdLeanXmss.Tprf ThresholdLeanXmss.Reduction.StagedRun
open ThresholdLeanXmss.Reduction.StagedCoupling.RunCommon
open Tsig (Point)

variable {C : Committee}

/-! ## Hash calls on the left side -/

/-- A computation of hash calls, as the code of `D` runs it on the left side. -/
def leftHash (answers : Answers) {β : Type} (oa : OracleComp HashSpec β) : StateT (LeftWorld C) ProbComp β :=
  StateT.mk (leftRun answers
    (liftM (liftM (liftM oa : RomComp β) : OracleComp (DistinguisherSpec C) β) : MonitorM C β))

/-- The same computation with each hash call to the left record. -/
def cacheHash (answers : Answers) {β : Type} (oa : OracleComp HashSpec β) : StateT (LeftWorld C) ProbComp β :=
  StateT.mk fun s => (fun z => (z.1, { s with cache := z.2 })) <$> answersRun answers (liftM oa : RomComp β) s.cache

theorem leftHash_pure (answers : Answers) {β : Type} (b : β) :
    leftHash (C := C) answers (pure b : OracleComp HashSpec β) = pure b := by
  ext s
  simp [leftHash, leftRun, answersRun]

theorem leftHash_bind (answers : Answers) {β γ : Type} (x : OracleComp HashSpec β) (f : β → OracleComp HashSpec γ) :
    leftHash (C := C) answers (x >>= f) = leftHash answers x >>= fun b => leftHash answers (f b) := by
  ext s
  simp only [leftHash, liftM_bind, leftRun_bind, StateT.run_bind, StateT.run_mk]

theorem cacheHash_pure (answers : Answers) {β : Type} (b : β) :
    cacheHash (C := C) answers (pure b : OracleComp HashSpec β) = pure b := by
  ext s
  simp [cacheHash, answersRun]

theorem cacheHash_bind (answers : Answers) {β γ : Type} (x : OracleComp HashSpec β) (f : β → OracleComp HashSpec γ) :
    cacheHash (C := C) answers (x >>= f) = cacheHash answers x >>= fun b => cacheHash answers (f b) := by
  ext s
  simp [cacheHash, answersRun]

/-- A hash call with no tag goes to the left record. -/
theorem leftHash_query (answers : Answers) {input : HashInput} (hx : ¬Tagged input) :
    leftHash (C := C) answers (liftM (HashSpec.query input) : OracleComp HashSpec _) =
      cacheHash answers (liftM (HashSpec.query input)) := by
  ext s
  simp [leftHash, cacheHash, leftRun_liftM, ← OracleComp.liftComp_eq_liftM]
  erw [simulateQ_spec_query, idealImpl_untagged hx s.ideal]
  simp [answersRun]
  erw [simulateQ_spec_query]
  rfl

/-- The search depends on the hash only at the inputs `P ‖ A ‖ payload`. -/
theorem search_congr {m : Type → Type} [Monad m] {H₁ H₂ : Array UInt64 → m Lanes4}
    (h : ∀ publicParam address payload,
      H₁ (thInput publicParam address payload) = H₂ (thInput publicParam address payload))
    (st : StateA) (e : LeafIndex) (message : Message) :
    LeanXmssStaged.search H₁ st e message = LeanXmssStaged.search H₂ st e message := by
  simp only [LeanXmssStaged.search, randomizerBase, LeanXmssStaged.IdealKey.prf, Internal.findCodeword_eq, messageDigest, th, h]

/-- A call of `H` with no tag goes to the left record. -/
theorem leftHash_H (answers : Answers) {x : Array UInt64} (hx : ¬Tagged (Hash.Keccak.lanesBytes x)) :
    leftHash (C := C) answers (Unforgeability.H x) = cacheHash answers (Unforgeability.H x) := by
  show leftHash answers (HashSig.ofOutputLanes <$> (liftM (HashSpec.query _) : OracleComp HashSpec _)) =
    cacheHash answers (HashSig.ofOutputLanes <$> (liftM (HashSpec.query _) : OracleComp HashSpec _))
  rw [map_eq_bind_pure_comp, leftHash_bind, cacheHash_bind, leftHash_query answers hx]
  simp only [Function.comp_apply, leftHash_pure, cacheHash_pure]

/-- The search of the staged signer goes to the left record. -/
theorem leftHash_search (answers : Answers) (st : StateA) (e : LeafIndex) (message : Message) :
    leftHash (C := C) answers (LeanXmssStaged.search Unforgeability.H st e message) =
      cacheHash answers (LeanXmssStaged.search Unforgeability.H st e message) := by
  rw [LeanXmssStaged.search_map_monad (leftHash answers) (leftHash_pure answers) (leftHash_bind answers),
    LeanXmssStaged.search_map_monad (cacheHash answers) (cacheHash_pure answers) (cacheHash_bind answers)]
  exact search_congr
    (fun publicParam address payload => leftHash_H answers (not_tagged_thInput publicParam address payload))
    st e message

/-- The commitment goes to the left record. -/
theorem leftHash_commitment (answers : Answers) (publicParam : PublicParam) (e : LeafIndex) (seed : Digest) :
    leftHash (C := C) answers (LeanXmssStaged.commitment Unforgeability.H publicParam e seed) =
      cacheHash answers (LeanXmssStaged.commitment Unforgeability.H publicParam e seed) := by
  simp only [LeanXmssStaged.commitment, leftHash_bind, cacheHash_bind, leftHash_pure, cacheHash_pure]
  rw [leftHash_H answers (not_tagged_of_lane3 _ rfl)]

/-- A computation of hash calls on the left record, from an agreeing record. -/
theorem cacheHash_run (answers : Answers) {β : Type} (oa : OracleComp HashSpec β) (s : LeftWorld C)
    (hs : s.cache.AgreesWithFn answers) :
    ∃ next : HashSpec.QueryCache, (cacheHash answers oa).run s =
      pure (evalWithAnswerFn answers oa, { s with cache := next }) ∧ next.AgreesWithFn answers := by
  obtain ⟨next, hrun, hnext⟩ := answersRun_hash answers oa s.cache hs
  exact ⟨next, by simp [cacheHash, hrun], hnext⟩

/-- The lift of a computation of hash calls into the code of `D`. -/
abbrev liftD {β : Type} (oa : OracleComp HashSpec β) : OracleComp (DistinguisherSpec C) β :=
  liftM (liftM oa : RomComp β)

theorem liftD_pure {β : Type} (b : β) : liftD (C := C) (pure b : OracleComp HashSpec β) = pure b := by
  simp [liftD]

theorem liftD_bind {β γ : Type} (x : OracleComp HashSpec β) (f : β → OracleComp HashSpec γ) :
    liftD (C := C) (x >>= f) = liftD x >>= fun b => liftD (f b) := by
  simp [liftD]

/-- The commitment of `D` is the lift of the commitment over `H`. -/
theorem commitment_hashD (publicParam : PublicParam) (e : LeafIndex) (seed : Digest) :
    Tsig.commitment (hashD C) publicParam e seed = liftD (LeanXmssStaged.commitment Unforgeability.H publicParam e seed) := by
  rw [commitment_eq]
  simp only [LeanXmssStaged.commitment, liftD_bind, liftD_pure]
  rfl

/-- The search of `D` is the lift of the search over `H`. -/
theorem search_hashD (st : StateA) (e : LeafIndex) (message : Message) :
    LeanXmssStaged.search (hashD C).lanes st e message = liftD (LeanXmssStaged.search Unforgeability.H st e message) :=
  (LeanXmssStaged.search_map_monad liftD liftD_pure liftD_bind Unforgeability.H st e message).symm

/-! ## The parts of the right side -/

/-- A hash call of `R` under the answers. -/
theorem rightRun_hashQuery (answers : Answers) (x : HashInput) (w : StagedRun.World C)
    (hw : w.cache.AgreesWithFn answers) :
    ∃ next : HashSpec.QueryCache,
      rightRun answers (liftM (liftM (StagedSpec.query (.inl (.inr x))) : OracleComp StagedSpec _) : RM C _) w =
        pure (Id.run (answers x), { w with cache := next }) ∧ next.AgreesWithFn answers := by
  obtain ⟨next, hrun, hnext, -, -⟩ := answersImpl_hash_run answers x w.cache hw
  refine ⟨next, ?_, hnext⟩
  simp [rightRun, answersRun, StagedRun.signerImpl]
  erw [WriterT.run_monadLift', simulateQ_map, simulateQ_spec_query]
  simp [hrun]

/-- The commitment of `R` under the answers. -/
theorem rightRun_commitmentR (answers : Answers) (publicParam : PublicParam) (e : LeafIndex) (seed : Digest)
    (w : StagedRun.World C) (hw : w.cache.AgreesWithFn answers) :
    ∃ next : HashSpec.QueryCache, rightRun answers (commitmentR publicParam e seed) w =
      pure (evalWithAnswerFn answers (LeanXmssStaged.commitment Unforgeability.H publicParam e seed),
        { w with cache := next }) ∧
        next.AgreesWithFn answers := by
  obtain ⟨next, hrun, hnext⟩ := rightRun_hashQuery answers
    (Hash.Keccak.lanesBytes #[publicParam.lo, publicParam.hi, (LeanXmssStaged.commitmentAddress e).lo,
      (LeanXmssStaged.commitmentAddress e).hi, seed.lo, seed.hi, 0, 0]) w hw
  refine ⟨next, ?_, hnext⟩
  simp only [commitmentR, LeanXmssStaged.commitment, bind_assoc, pure_bind, rightRun_bind, hrun, rightRun_pure]
  rfl

/-- A kept `find`. -/
theorem rightRun_askFind_kept (answers : Answers) (w : StagedRun.World C) {e : LeafIndex}
    {found : Option (Randomizer × Vector (Fin CHAIN_LENGTH) V)} (hfind : w.r.finds e = some found) :
    rightRun answers (askFind e) w = pure (found, w) := by
  simp [askFind, rightRun_bind, rightRun_get, hfind, rightRun_pure]

/-- A new `find` under the answers is the search of the staged signer under the answers. -/
theorem rightRun_askFind_new (answers : Answers) (w : StagedRun.World C) (hw : w.cache.AgreesWithFn answers)
    {e : LeafIndex} {m : Message} (hfind : w.r.finds e = none) (hbound : w.r.bound e = some m)
    (hsigner : w.signer.bound e = some m) :
    ∃ next : HashSpec.QueryCache, rightRun answers (askFind e) w =
      pure (evalWithAnswerFn answers (LeanXmssStaged.search Unforgeability.H w.signer e m),
        { w with r := { w.r with finds := (Function.update w.r.finds e
                  (some (evalWithAnswerFn answers (LeanXmssStaged.search Unforgeability.H w.signer e m)))) },
                 log := (w.log ++ [⟨.find e m,
                   (evalWithAnswerFn answers (LeanXmssStaged.search Unforgeability.H w.signer e m)).map
                     fun result => .found result.1 result.2⟩]),
                 cache := next }) ∧ next.AgreesWithFn answers := by
  obtain ⟨next, hrun, hnext⟩ := rightRun_requestA answers (.find e m) w hw
  refine ⟨next, ?_, hnext⟩
  have hanswer : evalWithAnswerFn answers (answerA Unforgeability.H w.signer (.find e m)) =
      ((evalWithAnswerFn answers (LeanXmssStaged.search Unforgeability.H w.signer e m)).map
          fun result => .found result.1 result.2,
        w.signer) := by
    simp only [answerA, hsigner, ne_eq, not_true_eq_false, ↓reduceIte, evalWithAnswerFn_bind]
    rfl
  rw [hanswer] at hrun
  simp only [askFind, rightRun_bind, rightRun_get, hfind, hbound, hrun, pure_bind, rightRun_modify, rightRun_pure]
  rcases evalWithAnswerFn answers (LeanXmssStaged.search Unforgeability.H w.signer e m) with _ | ⟨r, c⟩ <;> rfl

end ThresholdLeanXmss.Reduction.StagedCoupling.Round2Proof
