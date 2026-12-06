module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.Game
public import ThresholdLeanXmssDkg.Proofs.Mpc.CopyQueries.CopyBirthday

/-!
# Security claims for a family of programs

The games use the output simulator of Goyal and Song and the unanimous abort model of Goldwasser
and Lindell. The errors account for seed generation, checks and copy hash collisions.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.SufCma (runIn)
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.Hash.Keccak (lanesBytes)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {C : Committee}

/-! ## The fixed errors -/

namespace MpcFamily

variable (F : MpcFamily C) (E : Type) [Field E] [Fintype E]

/-- The emulation error of one session, at the worst parameter and request. -/
def emulationError : ℝ≥0∞ :=
  Finset.univ.sup fun x : PublicParam × F.Request => Program.emulationError E (F.program x.1 x.2)

/-- The abort error of an honest session of `request`, at the worst parameter. -/
def abortError (request : F.Request) : ℝ≥0∞ :=
  Finset.univ.sup fun publicParam : PublicParam => Program.abortError E (F.program publicParam request)

end MpcFamily

/-- **Seed swap error.** Charge the probability of a query at an honest seed generation point once
in each game. -/
def seedSwapError (C : Committee) (q : ℕ) : ℝ := 2 * seedGenHashError C q

section Errors

variable (F : MpcFamily C) (E : Type) [Field E] [Fintype E] (sessions q : ℕ)

/-- **Run emulation error.** Add the risk of inconsistent honest keys to the emulation errors of
the individual sessions. -/
def mpcRunsError : ℝ := seedGenHashError C q + (sessions * F.emulationError E).toReal

/-- **Game emulation error.** Add the error for replacing the runs to the error for replacing the
seeds. -/
def mpcEmulationError : ℝ := mpcRunsError F E sessions q + seedSwapError C q

/-- **Copy hash error.** The birthday bound uses the adversary's query budget and the honest copy
queries in all openings, over the possible hash outputs. -/
def mpcCopyError : ℝ := ((q + sessions * F.batches * termHashes C) ^ 2 : ℕ) / 2 ^ 256

/-- **Correctness error.** Add the errors for inconsistent seeds, a wrong tuple or split view that
passes a check, and a copy hash collision. Charge each check once. -/
def mpcCorrectnessError : ℝ :=
  seedGenHashError C q + (sessions * F.emulationError E).toReal + mpcCopyError F sessions q

/-- **Security error.** Add the emulation error for the delivered games to the fault bound for the
real game. -/
def mpcSecurityError : ℝ := mpcEmulationError F E sessions q + mpcCorrectnessError F E sessions q

/-- The fixed error of `mpcCompleteness` for one session of `request`. -/
def mpcCompletenessError (request : F.Request) : ℝ :=
  derivedKeyCollision C + (F.abortError E request).toReal

end Errors

variable (C) in
/-- **Seed generation cell.** A commitment, derivation or shared key hash in seed generation. Only
these cells hold its hidden values. -/
def SeedGenCell (b : HashInput) : Prop :=
  (∃ (i j : C.Party) (reveal : List Seed), b = commitBytes .seedGen i j reveal) ∨
    (∃ (kind : KeyKind) (parts : List Seed), b = deriveBytes .seedGen kind parts) ∨
    ∃ keys : List Seed, b = sharedKeysBytes .seedGen keys

/-- In the world with the stream oracle, the vote of a family is the vote with the real hash. The
vote calls no hash with a key, and only such a hash reads the stream oracle. -/
theorem MpcFamily.runVote_hiddenHash (F : MpcFamily C) {ι : Type} {hs : OracleSpec ι}
    (real : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C) (publicParam : PublicParam)
    (request : F.Request) (out : F.Out) :
    F.runVote (hiddenHash real D) publicParam request out =
      Dkg.liftStreams (C := C) (F.runVote real publicParam request out) :=
  (QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => by cases t <;> rfl) _).symm

/-- On the byte oracle, the vote of a family calls only the hash oracle. -/
theorem MpcFamily.runVote_hashOnly (F : MpcFamily C) (aes : Aes) (publicParam : PublicParam)
    (request : F.Request) (out : F.Out) :
    AllQueriesSatisfy (F.runVote (romHash C aes) publicParam request out) (IsHashOnly HashSpec) := by
  refine AllQueriesSatisfy.simulateQ (allQueriesSatisfy_of_forall (P := fun _ => True)
    (fun _ => trivial) _) fun t _ => ?_
  cases t with
  | lanes x => exact (romHash_hashOnly (C := C) aes).1 x
  | voteTop leaves root =>
    exact allQueries_map _ (allQueries_map _
      ((allQueriesSatisfy_query_bind_iff _ _ _).2 ⟨trivial, fun _ => allQueriesSatisfy_pure _ _⟩))
  | voteBottom b tree =>
    exact allQueries_map _ (allQueries_map _
      ((allQueriesSatisfy_query_bind_iff _ _ _).2 ⟨trivial, fun _ => allQueriesSatisfy_pure _ _⟩))

/-- **The family is separated from the seed generation and from the copy hashes.** Its vote calls
no cell of the seed generation and no copy cell, and the clear evaluation of each program never
fails. A vote that calls the lanes on a cell of the seed generation, or a family whose public step
aborts, fails it. The premise is in the text of each generic claim. -/
structure MpcFamily.Separated (F : MpcFamily C) : Prop where
  vote_seedGenFree : ∀ (aes : Aes) (D : Coalition C) (publicParam : PublicParam)
    (request : F.Request) (out : F.Out),
    IsQueryBoundP (F.runVote (hiddenHash (romHash C aes) D) publicParam request out)
      (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) 0
  vote_copyFree : ∀ (aes : Aes) (D : Coalition C) (publicParam : PublicParam)
    (request : F.Request) (out : F.Out),
    IsQueryBoundP (F.runVote (hiddenHash (romHash C aes) D) publicParam request out)
      (WorldCounted (hs := HashSpec) (C := C) CopyCell) 0
  clearFrom_not_failed : ∀ {ι : Type} {hs : OracleSpec ι}
    (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) (seeds : C.Term → Seed)
    (second : Option (C.Term → Seed)) (publicParam : PublicParam) (request : F.Request)
    (st : ClearState F.Pub), st.failed = false →
      ∀ failed ∈ support (ClearState.failed <$> (F.program publicParam request).clearFrom hash seeds
        second st), failed = false

/-- The clear evaluation of a separated family does not fail, from a state with no abort. -/
theorem MpcFamily.Separated.not_failed {F : MpcFamily C} (sep : F.Separated) {ι : Type}
    {hs : OracleSpec ι} (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) (seeds : C.Term → Seed)
    (second : Option (C.Term → Seed)) (publicParam : PublicParam) (request : F.Request)
    (st : ClearState F.Pub) (hst : st.failed = false) :
    ∀ cs ∈ support ((F.program publicParam request).clearFrom hash seeds second st),
      cs.failed = false := fun cs h =>
  sep.clearFrom_not_failed hash seeds second publicParam request st hst _
    (by rw [support_map]; exact ⟨cs, h, rfl⟩)

/-- **The program opens only its output.** For each fixed hash that agrees with `Th` on the table,
the opened values of the clear evaluation are `F.leak` of its output (Goyal and Song, Theorem 2, the
simulator of the output phase gets only the output). -/
def MpcFamily.OpensOutput (F : MpcFamily C) (Th : HashInput → HashOutput) : Prop :=
  ∀ hash : Tsig.Hash C Id,
    (∀ x v, TreeGeneration.baseCache Th (lanesBytes x) = some v → hash.lanes x = (fixedHash C Th).lanes x) →
    ∀ (publicParam : PublicParam) (seeds : C.Term → Seed) (request : F.Request),
      (fun s => s.openings.map (·.1)) <$>
          (F.program publicParam request).clear (TreeGeneration.pureHash (hs := HashSpec) hash) seeds
            F.start =
        (fun s => F.leak (F.output s.pub)) <$>
          (F.program publicParam request).clear (TreeGeneration.pureHash (hs := HashSpec) hash) seeds
            F.start

/-- The gap of a game on the byte oracle to the same game with the streams under the hidden keys
from a random function. The game contains the oracle `Aux`. -/
def streamGap (cache : HashSpec.QueryCache) (byte : OracleComp (unifSpec + HashSpec) Bool)
    (hidden : OracleComp (unifSpec + StreamWorld HashSpec C) Bool) : ℝ :=
  |accepts cache byte - streamAccepts cache hidden|

/-- Two games that differ by `ε` in the world with the hidden streams differ by `ε` and the two
stream gaps on the byte oracle. -/
theorem abs_sub_le_add_gaps {a a' b b' ε : ℝ} (h : |a' - b'| ≤ ε) :
    |a - b| ≤ ε + |a - a'| + |b - b'| := by
  have h₁ := abs_sub_le a a' b
  have h₂ := abs_sub_le a' b' b
  rw [abs_sub_comm b' b] at h₂
  linarith

/-! ## The claims -/

section Claims

variable (F : MpcFamily C) {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (mode : ReshareMode)
  (sessions : ℕ)

/-- **Security with hidden streams.** For a separated family that opens only its output, the fixed
error bounds the gap between real and ideal acceptance for a static coalition, any auxiliary
oracle and a hash-bounded adversary under the committee cap. This adapts Goldwasser and Lindell's
unanimous abort without fairness and the output simulator of Goyal and Song. -/
def MpcSecurityHidden : Prop :=
  F.Separated → F.OpensOutput Th → C.n ≤ 32 →
    ∀ (D : Coalition C) (X : MpcAux HashSpec F) (A : MpcAdversary HashSpec F E X) (q : ℕ),
      MpcHashBounded mode sessions A q →
        |streamAccepts (TreeGeneration.baseCache Th)
            (mpcGame F (hiddenHash (romHash C aes) D) K mode D sessions A.liftStreams) -
          streamAccepts (TreeGeneration.baseCache Th)
            (mpcIdealGame F (hiddenHash (romHash C aes) D) K mode D sessions A.liftStreams)| ≤
          mpcSecurityError F E sessions q

/-- **Correctness with unanimous abort.** For a separated family under the committee and hash
budgets, the fixed error bounds inconsistent honest seeds, an incorrect honest output or
disagreement after a vote. The abort model follows Goyal and Song and the broadcast vote of
Goldwasser and Lindell. -/
def MpcCorrectnessHidden : Prop :=
  F.Separated → C.n ≤ 32 →
    ∀ (D : Coalition C) (X : MpcAux HashSpec F) (A : MpcAdversary HashSpec F E X) (q : ℕ),
      MpcHashBounded mode sessions A q →
        streamAccepts (TreeGeneration.baseCache Th)
            (mpcFaultGame F (hiddenHash (romHash C aes) D) K mode D sessions A.liftStreams) ≤
          mpcCorrectnessError F E sessions q

/-- The outputs of the honest run of one session of `request`. -/
def honestSessionOutputs (request : F.Request) : ProbComp (SessionOutputs F) :=
  runIn (lazyFrom (TreeGeneration.baseCache Th)) (honestSession F (romHash C aes) K mode request)

/-- The outputs of the dealer and the clear evaluation of `request`. -/
def dealerSessionOutputs (request : F.Request) : ProbComp (SessionOutputs F) :=
  runIn (lazyFrom (TreeGeneration.baseCache Th)) (dealerSession F (romHash C aes).toHash request)

end Claims

end ThresholdLeanXmss.Mpc
