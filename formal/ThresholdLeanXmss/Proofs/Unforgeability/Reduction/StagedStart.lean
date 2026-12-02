module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedCouplingStateLift
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedCouplingStateShapes

/-!
# The start of the staged hop

The key generation of the two sides on the common completion. The staged key generation asks the
commitment input of each leaf index. Under the answers this adds entries to the record of the right
side and changes no law. `completionLift` has the argument for the random oracle.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.StagedCoupling

open OracleComp OracleSpec ENNReal
open OracleComp.ProgramLogic.Relational
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open EthLib.Cryptography.SufCma (randomOracleModel runIn)
open LeanXmssStaged (PublicKeyA StateA IdealKey)
open ThresholdLeanXmss.Tprf
open Tsig (Point PublicOutput)

variable {C : Committee} {d : PendingInduction C}

/-! ## The parts of the start -/

/-- Under the answers, `P` of the staged public key is `P` of the ideal key, and the visible top
tree of the dealer of `D` on that key is the top tree of the staged public key. The run reads `f`
at the starts and the seeds of the top keys, so it keeps the state of the ideal experiment. The
record before the run agrees with the answers. -/
def StartTop (C : Committee) : Prop :=
  ∀ (answers : Answers) (key : IdealKey) (pk : PublicKeyA) (initial : StateA) (rest : Point → BitVec 128)
    (sim : SimulatorState C) (cache : HashSpec.QueryCache),
    cache.AgreesWithFn answers → KeygenUnder answers key pk initial →
      pk.publicKey.publicParam = key.publicParam ∧
        ∀ z ∈ support (answersRun answers ((simulateQ idealImpl
            (Tsig.topTree (hashD C) key.publicParam (valueSeeds C))).run (Log.empty, ⟨key, fun _ => none, rest⟩, sim)) cache),
          z.1.1 = ⟨pk.topChainEnds, pk.publicKey.root⟩ ∧ z.1.2 = (Log.empty, ⟨key, fun _ => none, rest⟩, sim)

/-- The key generation on the common completion. The two starts have one key and one state of the
simulator, and they give `SharedAt` and `Synced`. So the public outputs of the two sides are equal.
Its content is `StartTop`, the equal visible top tree and `P`. -/
def StartCore (C : Committee) : Prop :=
  ∀ answers : Answers, RelTriple (leftStart (C := C) answers) (rightStart answers) fun a b =>
    SharedAt answers b.1 a b.2 ∧ Synced a b.2

/-- The facts of the staged side at the start, from the start facts of the staged invariants, the
replay facts and the pending-query induction. -/
def StartInner (d : PendingInduction C) : Prop :=
  ∀ answers : Answers, ∀ z ∈ support (rightStart (C := C) answers),
    Inner answers z.1 .idle z.2.r.log z.2 ∧ d.Inv z.1 .idle z.2.r.log ⟨false, z.2.r, z.2.signer, z.2.log, z.2.cache⟩

/-- The two parts `StartCore` and `StartInner` give the start contract. -/
theorem startContract_of_parts (hcore : StartCore C) (hinner : StartInner d) : StartContract d := by
  intro answers
  refine relTriple_post_mono (relTriple_and_support (hcore answers)) fun a b hab => ?_
  obtain ⟨⟨hshared, hsynced⟩, -, hb⟩ := hab
  obtain ⟨hin, hpending⟩ := hinner answers b hb
  exact ⟨hshared, hsynced, hin, hpending⟩

/-! ## The start of the staged side is a start of the pending-query induction -/

/-- A start under the answers is a `Start` on the random oracle. Its record agrees with the answers,
and its log of the threshold-PRF experiment is empty. -/
theorem start_of_rightStart (answers : Answers) (z : PublicKeyA × StagedRun.World C)
    (hz : z ∈ support (rightStart answers)) :
    Start z.1 ⟨false, z.2.r, z.2.signer, z.2.log, z.2.cache⟩ ∧ z.2.cache.AgreesWithFn answers ∧
      ∃ sim, z.2.r = RState.init sim := by
  simp only [rightStart, support_map, Set.mem_image] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨hrom, hagrees⟩ := answersSupport answers _ (startRun C) ∅ (fun t r h => by simp at h) y hy
  exact ⟨⟨y, hrom, rfl, rfl⟩, hagrees, _, rfl⟩

/-- The invariant of the pending-query induction holds at a start under the answers. -/
theorem start_pending (d : PendingInduction C) (answers : Answers) (z : PublicKeyA × StagedRun.World C)
    (hz : z ∈ support (rightStart answers)) :
    d.Inv z.1 .idle z.2.r.log ⟨false, z.2.r, z.2.signer, z.2.log, z.2.cache⟩ := by
  obtain ⟨hstart, -, sim, hsim⟩ := start_of_rightStart answers z hz
  rw [hsim] at hstart ⊢
  exact d.start _ _ hstart

/-- The replay facts at the start, namely the start facts of the staged invariants, the replay
facts and the key family of the first state of the staged signer. -/
def StartReplay (C : Committee) : Prop :=
  ∀ answers : Answers, ∀ z ∈ support (rightStart (C := C) answers),
    StagedRun.LogInv z.1 z.2 ∧ ReplayFacts.Replay z.2 ∧
      ∃ initial, KeygenUnder answers z.2.signer.key z.1 initial ∧
        LeanXmssStaged.CappedChain.KeyFamily z.2.cache initial z.2.signer

/-- The replay facts at the start give each fact of the staged side at the start. -/
theorem startInner_of_replay (hreplay : StartReplay C) : StartInner d := by
  intro answers z hz
  obtain ⟨-, hagrees, sim, hsim⟩ := start_of_rightStart answers z hz
  obtain ⟨hlogInv, hrep, hfamily⟩ := hreplay answers z hz
  have hpending := start_pending d answers z hz
  refine ⟨⟨hagrees, hlogInv, hrep, ⟨fun e seed hopen => ?_, fun e o hfind => ?_⟩, hfamily,
    d.content _ _ _ _ hpending⟩, hpending⟩
  · rw [hsim] at hopen
    cases hopen
  · rw [hsim] at hfind
    cases hfind

end ThresholdLeanXmss.Reduction.StagedCoupling
