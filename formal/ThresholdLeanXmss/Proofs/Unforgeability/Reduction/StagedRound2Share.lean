module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedRound2Run
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedShareCommon

/-!
# The loop of shares of a round 2

- `ofFnInOrder_coupled` couples two loops of `ofFnInOrder` step by step.
- `inner_step`, `inner_commitmentR`, `inner_askFind` and `inner_frame` give `Inner` between the
  parts of a round 2.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.StagedCoupling.Round2Proof

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open LeanXmssStaged (PublicKeyA)
open ThresholdLeanXmss.Tprf ThresholdLeanXmss.Reduction.StagedRun
open ThresholdLeanXmss.Reduction.StagedCoupling.RunCommon ThresholdLeanXmss.Reduction.StagedCoupling.ShareCommon
open ThresholdLeanXmss.Reduction.ExposureProof (withBit)
open Tsig (Point)

variable {C : Committee}

-- A hypothesis `z ∈ support prog` used as a term makes Lean unfold the whole program otherwise.
attribute [local irreducible] MonadAttach.support

/-- Two loops of `ofFnInOrder`, coupled step by step on a relation. -/
theorem ofFnInOrder_coupled {answers : Answers} {I : LeftWorld C → StagedRun.World C → Prop} {α : Type} (n : ℕ)
    (left : Fin n → MonitorM C α) (right : Fin n → RM C α)
    (hstep : ∀ l s w, I s w → RelTriple (leftRun answers (left l) s) (rightRun answers (right l) w)
      fun a b => a.1 = b.1 ∧ I a.2 b.2)
    (s : LeftWorld C) (w : StagedRun.World C) (hI : I s w) :
    RelTriple (leftRun answers (HashSig.ofFnInOrder n left) s) (rightRun answers (HashSig.ofFnInOrder n right) w)
      fun a b => a.1 = b.1 ∧ I a.2 b.2 := by
  suffices h : ∀ (k : ℕ) (acc : Array α) (hk : acc.size + k = n) (s : LeftWorld C) (w : StagedRun.World C), I s w →
      RelTriple (leftRun answers (HashSig.ofFnInOrder.go n left k acc hk) s)
        (rightRun answers (HashSig.ofFnInOrder.go n right k acc hk) w) fun a b => a.1 = b.1 ∧ I a.2 b.2 from
    h n _ _ s w hI
  intro k
  induction k with
  | zero =>
    intro acc hk s w hI
    simp only [HashSig.ofFnInOrder.go, leftRun_pure, rightRun_pure]
    exact relTriple_pure_pure ⟨rfl, hI⟩
  | succ k ih =>
    intro acc hk s w hI
    simp only [HashSig.ofFnInOrder.go, leftRun_bind, rightRun_bind]
    refine relTriple_bind (hstep _ s w hI) fun a b hab => ?_
    rw [hab.1]
    exact ih _ _ a.2 b.2 hab.2

/-! ## The staged side between the parts of a round 2 -/

/-- `Inner` holds after a step that keeps the facts of the staged invariants and the saved
searches, with the invariant of the pending-query induction at the end. -/
theorem inner_step {answers : Answers} {pk : PublicKeyA} {pending pending' : Pending C} {next next' : Log C}
    {α : Type} {m : RM C α} {w : StagedRun.World C} (hin : Inner answers pk pending next w)
    (hkeeps : ∀ initial, Triple (fun w => ReplayKey.KeyReplay pk initial w ∧ ReplayFailed.FindsAll w) m
      fun _ w => ReplayKey.KeyReplay pk initial w ∧ ReplayFailed.FindsAll w)
    {z : α × StagedRun.World C} (hz : z ∈ support (rightRun answers m w))
    (hinv : (hopInduction C).Inv pk pending' next' (withBit false z.2)) : Inner answers pk pending' next' z.2 := by
  obtain ⟨hrom, hagrees⟩ := rightRun_support m w hin.agrees z hz
  exact inner_of_keeps hkeeps hin z hrom hagrees ((hopInduction C).content _ _ _ _ hinv)

/-- `Inner` and the invariant after the commitment of `R`. -/
theorem inner_commitmentR {answers : Answers} {pk : PublicKeyA} {w : StagedRun.World C}
    (hin : Inner answers pk .idle w.r.log w) (hinv : (hopInduction C).Inv pk .idle w.r.log (withBit false w))
    (publicParam : PublicParam) (e : LeafIndex) (seed : Digest) {z : Digest × StagedRun.World C}
    (hz : z ∈ support (rightRun answers (commitmentR publicParam e seed) w)) (hr : z.2.r = w.r) :
    Inner answers pk .idle z.2.r.log z.2 ∧ (hopInduction C).Inv pk .idle z.2.r.log (withBit false z.2) := by
  obtain ⟨hrom, -⟩ := rightRun_support _ w hin.agrees z hz
  have hinv' : (hopInduction C).Inv pk .idle z.2.r.log (withBit false z.2) :=
    ⟨keeps_commitmentR (ReplayFacts.replayObligations pk) _ _ _ w hinv.1 z hrom, by
      show ExposureProof.Core _ z.2.r.log z.2.r
      rw [hr]
      exact hinv.2⟩
  exact ⟨inner_step hin (fun initial => keeps_commitmentR (ReplayFailed.findsObligations pk initial) _ _ _) hz hinv',
    hinv'⟩

/-- `Inner` and the invariant after a `find` of `R` at a leaf index with a kept seed. -/
theorem inner_askFind {answers : Answers} {pk : PublicKeyA} {w : StagedRun.World C}
    (hin : Inner answers pk .idle w.r.log w) (hinv : (hopInduction C).Inv pk .idle w.r.log (withBit false w))
    {e : LeafIndex} {seed : Digest} (hopen : w.r.openings e = some (some seed))
    {z : Option (Randomizer × Vector (Fin CHAIN_LENGTH) V) × StagedRun.World C}
    (hz : z ∈ support (rightRun answers (askFind e) w)) :
    Inner answers pk .idle z.2.r.log z.2 ∧ (hopInduction C).Inv pk .idle z.2.r.log (withBit false z.2) := by
  obtain ⟨hrom, hagrees⟩ := rightRun_support _ w hin.agrees z hz
  have hinv' := (ExposureProof.askFind_inv hinv e false hrom).1
  obtain ⟨initial, hkeygen, hfamily⟩ := hin.family
  obtain ⟨⟨⟨hlog, hrep⟩, hfamily'⟩, hfinds⟩ := (ReplayFailed.findsObligations pk initial).find e w
    ⟨⟨⟨⟨hin.logInv, hin.replay⟩, hfamily⟩, hin.findAll⟩, seed, hopen⟩ z hrom
  have hkey : z.2.signer.key = w.signer.key := hfamily'.1.trans hfamily.1.symm
  exact ⟨⟨hagrees, hlog, hrep, hfinds, ⟨initial, hkey ▸ hkeygen, hfamily'⟩, (hopInduction C).content _ _ _ _ hinv'⟩,
    hinv'⟩

/-- `Inner` holds after a change of `R` that keeps each field of `Frame`, with the invariant of the
pending-query induction at the end. -/
theorem inner_frame {answers : Answers} {pk : PublicKeyA} {pending pending' : Pending C} {next next' : Log C}
    {w w' : StagedRun.World C} (hin : Inner answers pk pending next w) (hframe : Frame w w')
    (hinv : (hopInduction C).Inv pk pending' next' (withBit false w')) : Inner answers pk pending' next' w' := by
  obtain ⟨initial, hkeygen, hfamily⟩ := hin.family
  obtain ⟨⟨⟨hlog, hrep⟩, hfamily'⟩, hfinds⟩ := (ReplayFailed.findsObligations pk initial).frame w w'
    ⟨⟨⟨hin.logInv, hin.replay⟩, hfamily⟩, hin.findAll⟩ hframe
  refine ⟨hframe.2.2.1 ▸ hin.agrees, hlog, hrep, hfinds, ⟨initial, hframe.1 ▸ hkeygen, hfamily'⟩,
    (hopInduction C).content _ _ _ _ hinv⟩

end ThresholdLeanXmss.Reduction.StagedCoupling.Round2Proof
