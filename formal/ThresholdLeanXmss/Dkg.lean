import ThresholdLeanXmss.Sign

/-!
# The claims of the setup

The error terms and the three claims of the setup by DKG. The claims are at the end of the file.
-/

set_option autoImplicit false

open OracleComp OracleSpec HashSig LeanXmss ENNReal

noncomputable section

namespace ThresholdLeanXmss

attribute [local instance] Classical.propDecidable

section

variable {C : Committee} {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

variable (K : Constants C E) (circuits : Circuits) (settings : Settings) (runLimit : ℕ)

/-! ## The error terms of the setup -/

/-- The number `C(n, t - 1)` of terms of a committee. -/
def termCount (C : Committee) : ℕ := C.n.choose (C.t - 1)

/-- The hashes of two values of each term at each operator. -/
def termHashes (C : Committee) : ℕ := 2 * C.n * termCount C

/-- The checked batches of one run of a tree. -/
def treeBatches : Tree → ℕ
  | .top => (chunks settings.batchSize topJobs).length
  | .bottom b => (chunks settings.batchSize (bottomJobs b)).length +
      (chunks settings.batchSize (signJobs b fun _ => digit 0)).length

/-- The soundness error of one check with `d` coins and `R` halving steps (GS20, Lemmas 8 to 10),
with `q / |E|²` for each coin key that a counted call can hit. -/
def checkErrorOf (d R q : ℕ) : ℝ :=
  (d + 2 * (R + 1) : ℕ) / (Fintype.card E - 2 : ℝ) + ((R + 2) * q : ℕ) / (Fintype.card E : ℝ) ^ 2

/-- A bound on the probability that the coins of an honest check with `R` halving steps fail. -/
def coinFailure (R : ℕ) : ℝ :=
  (sliceBits : ℝ) / Fintype.card E + (R + 1 : ℕ) * (2 / Fintype.card E : ℝ) ^ challengeTries

/-- A bound on the probability that two of `k` coin keys collide. -/
def coinKeyCollision (k : ℕ) : ℝ := (k ^ 2 : ℕ) / 2 ^ 257

/-- A bound on the probability that an honest check of some batch of a tree aborts. -/
def treeAbortError (tree : Tree) : ℝ :=
  let batches := treeBatches settings tree
  let halvingCount := maxBatch circuits settings fun jobs => halvings (tupleCount jobs)
  batches * coinFailure (E := E) halvingCount + coinKeyCollision (batches * (halvingCount + 2))

/-- The honest points of `H` in the seed generation that a counted call must not hit. -/
def seedGenSecrets (C : Committee) : ℕ :=
  C.n * (1 + termCount C + C.n) + 1 + termCount C + C.n.choose 2 + C.n ^ 2

/-- The birthday bound of the counted calls and the honest points of the seed generation. -/
def seedGenHashError (C : Committee) (q : ℕ) : ℝ := ((q + seedGenSecrets C) ^ 2 : ℕ) / 2 ^ 256

/-- The honest points of `H` in a PRSS setup that a counted call must not hit. -/
def prssSetupSecrets (C : Committee) : ℕ :=
  C.n * (termCount C + C.n) + termCount C + C.n.choose 2 + C.n ^ 2

/-- The birthday bound of the counted calls and the honest points of a PRSS setup. -/
def prssSetupHashError (C : Committee) (q : ℕ) : ℝ := ((q + prssSetupSecrets C) ^ 2 : ℕ) / 2 ^ 256

/-- A bound on the probability that two derived keys of one kind are equal. -/
def derivedKeyCollision (C : Committee) : ℝ :=
  (termCount C ^ 2 + C.n.choose 2 ^ 2 : ℕ) / 2 ^ 256

/-- The PRSS keys of one setup, one for each term and one for each pair. -/
def prssKeyCount (C : Committee) : ℕ := termCount C + C.n.choose 2

/-- A bound on the probability that a counted call hits a hidden PRSS key or that two dealt keys are
equal. -/
def prssRandHashError (C : Committee) (q : ℕ) : ℝ := (prssKeyCount C * (q + prssKeyCount C) : ℕ) / 2 ^ 256

/-! ## The cost of the reduction -/

/-- The PRSS setups of a run of a tree. -/
def treeSetups : Tree → ℕ
  | .top => 1
  | .bottom _ => 2

/-- The points of the jobs of one run of a tree. -/
def treePoints : Tree → ℕ
  | .top => (topJobs.map (·.points.length)).sum
  | .bottom b => ((bottomJobs b).map (·.points.length)).sum + chainCount

/-- An upper bound on the calls to `H` that `dkgReduction` forwards in one run of a tree. -/
def treeReductionCalls (C : Committee) : Tree → ℕ
  | .top => C.n * (2 * termCount C * treePoints .top + 2 ^ (layerHeight + 1) - 1)
  | .bottom b => C.n * (2 * termCount C * treePoints (.bottom b) + 2 ^ (layerHeight + 2) + 3 * chainCount)

/-- An upper bound on the calls of `dkgReduction` beyond the calls of the adversary, for `runLimit`
runs of each tree. -/
def dkgOverhead (C : Committee) : ℕ :=
  runLimit * (treeReductionCalls C .top + ∑ b : Fin (2 ^ layerHeight), treeReductionCalls C (.bottom b))

/-! ## The PRF advantage of the streams -/

/-- The streams under the hidden keys, with one independent 128-bit key for each pair of a key name
and a hash output. -/
def hiddenStreams (aes : Aes) :
    PRFScheme (KeyName C × HashOutput → Digest) ((KeyName C × HashOutput) × ℕ × ℕ × ℕ) Bit where
  keygen := $ᵗ (KeyName C × HashOutput → Digest)
  eval keys input := aes.eval (keys input.1) input.2

/-- The PRF oracle of the streams under the hidden keys. -/
abbrev StreamSpec (C : Committee) := PRFScheme.PRFOracleSpec ((KeyName C × HashOutput) × ℕ × ℕ × ℕ) Bit

/-- The reduction to `hiddenStreams`. It runs `game`, and each honest stream under a key that `D`
lacks comes from the PRF oracle (CDI05). -/
def prgReduction (prims : Primitives) (D : C.Coalition) (game : OracleComp (WorldSpec C) Bool) :
    PRFScheme.PRFAdversary ((KeyName C × HashOutput) × ℕ × ℕ × ℕ) Bit :=
  let lift := fun {α : Type} (oa : StateT (HashCache C) ProbComp α) =>
    (StateT.mk fun s => liftComp (oa.run s) (StreamSpec C) : StateT (HashCache C) (OracleComp (StreamSpec C)) α)
  let real : QueryImpl (LocalSpec C) (StateT (HashCache C) (OracleComp (StreamSpec C))) :=
    fun t => lift (localAnswer prims t)
  let honest : QueryImpl (LocalSpec C) (StateT (HashCache C) (OracleComp (StreamSpec C))) := fun t =>
    match t with
    | .inr (.inr x) => if Hidden D x.1 then
        StateT.lift (query (spec := StreamSpec C) (.inr ((x.1, x.2.1), x.2.2)))
      else real (.inr (.inr x))
    | t => real t
  let programming : QueryImpl (ProgramSpec C) (StateT (HashCache C) (OracleComp (StreamSpec C))) :=
    fun x => lift (programAnswer x)
  (simulateQ ((real + programming) + honest) game).run' ∅

/-- The multi-key PRF advantage of `prgReduction` on `game`, for AES-128 under the keys that `D` lacks. -/
def streamAdvantage (prims : Primitives) (D : C.Coalition) (game : OracleComp (WorldSpec C) Bool) : ℝ :=
  (PRFScheme.prfAdvantage (hiddenStreams prims.aes) (prgReduction prims D game)).toReal

/-! ## The error of `DkgCorrectness` -/

/-- A bound on the probability that one of `n` new hash cells meets one of `k` earlier cells or
another new cell. -/
def splitRisk (k n : ℕ) : ℝ :=
  (((k + n : ℕ) : ℝ) ^ 2 - (k : ℝ) ^ 2) / (2 * 2 ^ 256)

/-- A bound on the probability that a coin key of a check of `count` tuples meets a cached key. -/
def soundHashError (count q : ℕ) : ℝ :=
  ((halvings count + 2) * (q + halvings count + 2) : ℕ) / 2 ^ 256

/-- An upper bound on the PRSS setups that a game tries, with the aborted tries. -/
def gameSetups : ℕ := runLimit * (1 + 2 * 2 ^ layerHeight)

/-- An upper bound on the checked batches of a game, with the aborted tries. -/
def gameBatches : ℕ :=
  runLimit * (treeBatches settings .top + ∑ b : Fin (2 ^ layerHeight), treeBatches settings (.bottom b))

/-- An upper bound on the coin keys of the honest operators in a game. -/
def gameCoinKeys (C : Committee) : ℕ :=
  gameBatches settings runLimit * C.n * (maxBatch circuits settings (fun jobs => halvings (tupleCount jobs)) + 2)

/-- The history and digest cells of a game, of the adversary and of the honest operators. -/
def splitBudget (C : Committee) (q : ℕ) : ℕ := q + gameBatches settings runLimit * termHashes C

/-- The error of a collision of two echo hashes of the PRSS setups. -/
def echoError (C : Committee) (q : ℕ) : ℝ :=
  ((q + gameSetups runLimit * C.n ^ 2) ^ 2 : ℕ) / 2 ^ 257

/-- The error of a collision of two derived keys of the PRSS setups. -/
def reuseError (C : Committee) (q : ℕ) : ℝ :=
  ((q + gameSetups runLimit * C.n * (termCount C + C.n)) ^ 2 : ℕ) / 2 ^ 257

/-- The error of a PRSS setup of a run of `tree` that repeats the derivation input of a hidden key
of an earlier setup. -/
def freshError (C : Committee) (tree : Tree) : ℝ :=
  (treeSetups tree * prssKeyCount C * (gameSetups runLimit + treeSetups tree) : ℕ) / 2 ^ 256

/-- The error of a collision of two copy hashes. -/
def copyError (C : Committee) (q : ℕ) : ℝ := ((splitBudget settings runLimit C q) ^ 2 : ℕ) / 2 ^ 256

/-- The error of a collision of two history and digest cells. -/
def splitError (C : Committee) (q : ℕ) : ℝ := splitRisk 0 (splitBudget settings runLimit C q)

/-- The tuple counts of the batches of all ceremonies. -/
@[irreducible] def batchCounts : Finset ℕ :=
  Finset.univ.biUnion fun x : PublicParameter × Fin (2 ^ layerHeight) × Encoding =>
    ((([topJobs, bottomJobs x.2.1, signJobs x.2.1 x.2.2].flatMap (chunks settings.batchSize)).map
      fun jobs => tupleCount (runCircuits circuits x.1 jobs)).toFinset)

/-- The error of the check of one batch of `count` tuples. It has the soundness of the check, a coin
key that meets a cached key, and the hiding of the salted digests. -/
def batchCheckError (C : Committee) (q count : ℕ) : ℝ :=
  checkErrorOf (E := E) (coins count) (halvings count) (2 * q + 2 * gameCoinKeys circuits settings runLimit C) +
    soundHashError count (2 * q + 4 * gameCoinKeys circuits settings runLimit C) +
    ((C.terms.length * (6 * q + 2 * (gameBatches settings runLimit * termHashes C) + (C.n + 1) * C.terms.length) :
      ℕ) : ℝ) / 2 ^ 256

/-- The error of the check of one batch, at the worst tuple count. -/
def checkErrorMax (C : Committee) (q : ℕ) : ℝ :=
  ((batchCounts circuits settings).sup fun count =>
    (batchCheckError (E := E) circuits settings runLimit C q count).toNNReal : NNReal)

/-- The error of one run of `tree`, from the checks of its batches and its fresh hidden keys. -/
def runError (C : Committee) (q : ℕ) (tree : Tree) : ℝ :=
  treeBatches settings tree * checkErrorMax (E := E) circuits settings runLimit C q + freshError runLimit C tree

/-- The honest calls of `H` in the PRSS setups of a game. -/
def honestSetupCalls (C : Committee) : ℕ := gameSetups runLimit * C.n * (4 * C.n + termCount C)

/-- The honest known keys of the PRSS setups of a game. -/
def honestKnownKeys (C : Committee) : ℕ := gameSetups runLimit * C.n * (termCount C + C.n)

/-- A bound on a hit or a collision of the hidden PRSS keys, which are fresh in each PRSS setup of a
game. -/
def freshKeyError (C : Committee) (q : ℕ) : ℝ :=
  gameSetups runLimit * prssRandHashError C (q + honestKnownKeys runLimit C + gameSetups runLimit * prssKeyCount C)

/-- The error of `DkgCorrectness`. It pays inconsistent seeds, a known hidden PRSS key, a collision
of hashes, and a wrong output of a run, for `runLimit` runs of each tree. -/
def dkgCorrectnessError (C : Committee) (q : ℕ) : ℝ :=
  seedGenHashError C q +
    (gameSetups runLimit * (prssSetupHashError C (2 * q + honestSetupCalls runLimit C) / 2) +
      freshKeyError runLimit C q) +
    echoError runLimit C q + reuseError runLimit C q + copyError settings runLimit C q +
    splitError settings runLimit C q +
    runLimit * (runError (E := E) circuits settings runLimit C q .top +
      ∑ b : Fin (2 ^ layerHeight), runError (E := E) circuits settings runLimit C q (.bottom b))

/-! ## The error of `DkgSecurityPreservation` -/

/-- The error of a first hit. A counted call hits a hidden seed, a derive input or a salt, a hidden
emulated seed equals a dealer seed, or the parameter or a known term seed differs from the dealer. -/
def privacyHitError (C : Committee) (q : ℕ) : ℝ :=
  ((2 * q * (C.n * termCount C) +
    (q + gameBatches settings runLimit * C.n * termCount C) *
      (gameBatches settings runLimit * C.n * termCount C) +
    2 * (C.n * termCount C ^ 2) : ℕ) : ℝ) / 2 ^ 256 + seedGenHashError C q / 2

/-- The target error of the step from one real run of `tree` to an emulated run. -/
def privacyStepError (C : Committee) (tree : Tree) (q : ℕ) : ℝ :=
  ((2 * treeBatches settings tree * termHashes C * splitBudget settings runLimit C q +
    treeSetups tree * prssKeyCount C * (2 * gameSetups runLimit + treeSetups tree) +
    treeBatches settings tree * (C.n * termCount C) *
      (gameBatches settings runLimit * (C.n * termCount C)) : ℕ) : ℝ) / 2 ^ 256 +
    4 * copyError settings runLimit C q

/-- The error of `DkgSecurityPreservation`, the sum of the errors of the hops of its proof. It is a
target bound. -/
def dkgError (C : Committee) (q : ℕ) : ℝ :=
  dkgCorrectnessError (E := E) circuits settings runLimit C q + seedGenHashError C q +
    2 ^ layerHeight * searchFailure + privacyHitError settings runLimit C q +
    runLimit * (privacyStepError settings runLimit C .top q +
      ∑ b : Fin (2 ^ layerHeight), privacyStepError settings runLimit C (.bottom b) q)

/-! ## The errors of `DkgCompleteness` -/

/-- A bound on the probability that an honest operator has no keys, no top tree or no bottom tree
`b` after the honest run. -/
def dkgAbortError (C : Committee) (b : Fin (2 ^ layerHeight)) : ℝ :=
  derivedKeyCollision C + treeAbortError (E := E) circuits settings .top +
    treeAbortError (E := E) circuits settings (.bottom b) + searchFailure

/-- A bound on the distance of the honest run of the setup and of bottom tree `b` to `dealerKeyGen`. -/
def dkgCompletenessError (C : Committee) (b : Fin (2 ^ layerHeight)) : ℝ :=
  derivedKeyCollision C + treeAbortError (E := E) circuits settings .top +
    treeAbortError (E := E) circuits settings (.bottom b)

end

section

variable {C : Committee} {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

variable (prims : Primitives) (K : Constants C E) (circuits : Circuits) (settings : Settings) (runLimit : ℕ)

/-! ## The claims of the setup -/

/-- The circuits compute the jobs of leanXMSS, namely the chain steps and the commitment, with the
fixed function `Th`. -/
def CircuitsCompute (Th : HashInput → HashOutput) : Prop :=
  ∀ (parameter : PublicParameter) (job : Job) (F : Point → Digest), job.points.length = job.kind.arity →
    (circuits parameter job.kind).eval ((job.points.map F).flatMap bitsOfDigest) =
      referenceJob (m := Id) (fun oa => evalTh Th oa) F parameter job

/-- Security preservation of the real setup (Gurkan and others, Definition 8). For each static
coalition `D` and adversary `A` of budget `q`, the forger `reduction prims.aes D A` has cost at most
`q + dkgOverhead C`, and `A` wins `dkgTsigGame` at most `dkgError C q` plus the PRF advantage more
often than the forger wins `tsigGame`.

* The forger is explicit (Gurkan and others, the proofs of Lemmas 3 to 5).
* The bound is a fixed expression with the PRF advantage, and the forger has a cost. No source.
* The game is a threshold game, with the bottom trees in the signing phase. No source.
* The coalition of the setup is static, and `tsigGame` has adaptive corruption. No source.
* The abort is unanimous. GL05, Section 1.5, gives the broadcast of the status, and the vote on a
  hash of the public results has no source.
* `Th` is a fixed function that the circuits compute. No source.
* Each tree has at most `runLimit` atomic runs, and an operator keeps its first output. No source.
* The key and the trees of the win test are those of their first honest holders. No source.
* The adversary and the forger are bounded only by their queries. No source.
* The links are private and authenticated (GS20, Section 3.1). -/
def DkgSecurityPreservation (reduction : Aes → C.Coalition → DkgTsigAdversary C E → TsigAdversary C) : Prop :=
  0 < settings.batchSize →
    ∀ (D : C.Coalition) (A : DkgTsigAdversary C E) (q : ℕ), DkgTsigBounded circuits settings runLimit A q →
      (∀ pk top, QueryCostAtMost (reduction prims.aes D A pk top) adversaryCost (q + dkgOverhead runLimit C)) ∧
        accepts prims (dkgTsigGame K circuits settings runLimit D A) ≤
          accepts prims (tsigGame (reduction prims.aes D A)) + dkgError (E := E) circuits settings runLimit C q +
            streamAdvantage prims D (dkgTsigGame K circuits settings runLimit D A)

/-- Correctness with unanimous abort of the real setup. For each static coalition `D` and adversary
`A` of budget `q`, inconsistent honest seeds, a wrong output of a run or a split of the honest
operators after a vote occur with probability at most `dkgCorrectnessError C q` plus the PRF advantage.

* Gurkan and others, Definition 6, gives the agreement on one public key. Consistent seeds and
  reference outputs in its place have no source.
* A common abort is no win, and a split is a win (GL05, Definition 3, delivery).
* The tests also take the outputs that the vote discards. No source.
* The bound is a fixed expression with the PRF advantage. No source.
* The claim omits the second clause of Definition 6, the reconstruction. No source.
* `Th` is a fixed function. No source.
* Each tree has at most `runLimit` atomic runs, and an operator keeps its first output. No source.
* The seeds of the game are those of the first honest holder of each term. No source.
* The adversary is bounded only by its queries. No source.
* The links are private and authenticated (GS20, Section 3.1). -/
def DkgCorrectness : Prop :=
  0 < settings.batchSize → 0 < runLimit →
    ∀ (D : C.Coalition) (A : DkgTsigAdversary C E) (q : ℕ), DkgTsigBounded circuits settings runLimit A q →
      accepts prims (dkgTreeGame K circuits settings runLimit D A) ≤
        dkgCorrectnessError (E := E) circuits settings runLimit C q +
          streamAdvantage prims D (dkgTreeGame K circuits settings runLimit D A)

/-- Completeness of the real setup. In the honest run, some operator lacks its keys, the top tree or
bottom tree `b` with probability at most `dkgAbortError C b`, and the outputs are within
`dkgCompletenessError C b` of the outputs of `dealerKeyGen` in statistical distance.

* The bound on the abort has the form of Gurkan and others, Lemma 1.
* The distance to `dealerKeyGen` has no source.
* Each tree has at most `runLimit` runs, and an operator keeps its first output. No source. -/
def DkgCompleteness : Prop :=
  0 < settings.batchSize → 0 < runLimit →
    ∀ b : Fin (2 ^ layerHeight),
      (Pr{let r ← runWorld prims (honestDkg K circuits settings runLimit b)}[∃ i,
          (r.1 i).1 = none ∨ (r.1 i).2.1 = none ∨ (r.1 i).2.2 = none]).toReal ≤
          dkgAbortError (E := E) circuits settings C b ∧
        letI : MeasurableSpace (SetupOutputs C) := ⊤
        measureTVDist (Prod.fst <$> runWorld prims (honestDkg K circuits settings runLimit b))
            (Prod.fst <$> runWorld prims (dealerDkg b)) ≤
          dkgCompletenessError (E := E) circuits settings C b

end

end ThresholdLeanXmss
