module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedShareCommon

/-!
# The parts of a round 1 under the answers

- `leftRun_round1` writes the round 1 of `D` as its guard and one share under the new binding. The
  share reads no field of the monitor, so the new binding can come before it.
- `rightRun_askOpening_fresh` evaluates the first `opening` of a leaf index under the answers.
- `inner_round1Open` gives `Inner` and the invariant of the pending-query induction after the
  binding and the `opening` of `R`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.StagedCoupling.Round1Proof

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open LeanXmssStaged (PublicKeyA StateA answerA)
open ThresholdLeanXmss.Tprf ThresholdLeanXmss.Reduction.StagedRun
open ThresholdLeanXmss.Reduction.ExposureProof (withBit)
open ThresholdLeanXmss.Reduction.StagedCoupling.RunCommon ThresholdLeanXmss.Reduction.StagedCoupling.ShareCommon
open Tsig (Point SignerState)

variable {C : Committee}

-- A hypothesis `z ∈ support prog` used as a term makes Lean unfold the whole program otherwise.
attribute [local irreducible] MonadAttach.support

/-! ## The left side -/

/-- The left state with the binding of `m` at `e` in the signer of `D`. -/
def bindLeft (e : LeafIndex) (m : Message) (s : LeftWorld C) : LeftWorld C :=
  { s with monitor := { s.monitor with signer :=
      { s.monitor.signer with bound := Function.update s.monitor.signer.bound e (some m) } } }

/-- The round 1 of `D` is its guard and one share. The share runs from the state with the new
binding, as on the right side. -/
theorem leftRun_round1 (answers : Answers) (publicParam : PublicParam) (i : C.Party) (J : C.Quorum) (e : LeafIndex)
    (m : Message) (s : LeftWorld C) :
    leftRun answers (answerMonitored publicParam (.round1 i J e m)) s =
      if i ∈ s.monitor.signer.corrupt ∨ i ∉ J.1 ∨ (s.monitor.signer.bound e).any (· ≠ m) then pure (none, s)
      else (fun z => (some z.1, z.2)) <$>
        leftRun answers (liftM (shareD i J (.randomizer .bottom e) m) : MonitorM C Digest) (bindLeft e m s) := by
  simp only [answerMonitored, answerPlain, leftRun_bind, leftRun_get, pure_bind]
  split_ifs with hg
  · simp only [answerWith]
    simp only [hg, ↓reduceIte]
    simp [leftRun_modify, leftRun_pure]
    rfl
  · simp only [answerWith]
    simp only [hg, ↓reduceIte]
    simp [leftRun_liftM, leftRun_modify, leftRun_pure, answersRun, bindLeft]
    rw [leftRun_map, leftRun_liftM]
    simp only [Functor.map_map]
    rfl

/-! ## The right side -/

theorem answerR_round1 (pk : PublicKeyA) (i : C.Party) (J : C.Quorum) (e : LeafIndex) (m : Message) :
    answerR pk (.round1 i J e m) = (do
      let st ← get
      if i ∈ st.log.corrupt ∨ i ∉ J.1 ∨ (st.bound e).any (· ≠ m) then pure none else do
        modify fun st => { st with bound := Function.update st.bound e (some m) }
        let _ ← askOpening e
        evalR i J (.randomizer .bottom e) m) :=
  rfl

/-- The first `opening` of a leaf index under the answers is the seed of the key. The staged
signer binds the message. -/
theorem rightRun_askOpening_fresh (answers : Answers) (w : StagedRun.World C) (hw : w.cache.AgreesWithFn answers)
    {e : LeafIndex} {m : Message} (hopen : w.r.openings e = none) (hbound : w.r.bound e = some m)
    (hsigner : w.signer.bound e = none) :
    ∃ next : HashSpec.QueryCache, rightRun answers (askOpening e) w =
      pure (some (w.signer.key.seed .bottom e),
        { w with r := { w.r with openings :=
                   Function.update w.r.openings e (some (some (w.signer.key.seed .bottom e))) },
                 signer := w.signer.bind e m,
                 log := w.log ++ [⟨.opening e m, some (.opening e (w.signer.key.seed .bottom e))⟩],
                 cache := next }) ∧ next.AgreesWithFn answers := by
  obtain ⟨next, hrun, hnext⟩ := rightRun_requestA answers (.opening e m) w hw
  refine ⟨next, ?_, hnext⟩
  have hanswer : evalWithAnswerFn answers (answerA Unforgeability.H w.signer (.opening e m)) =
      (some (.opening e (w.signer.key.seed .bottom e)), w.signer.bind e m) := by
    simp only [answerA, LeanXmssStaged.StateA.refuses, hsigner, Option.any_none, Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [hanswer] at hrun
  simp only [askOpening, rightRun_bind, rightRun_get, hopen, hbound, hrun, pure_bind, rightRun_modify, rightRun_pure]

/-- The world of `R` with the binding of `m` at `e`. -/
abbrev bindRight (e : LeafIndex) (m : Message) (w : StagedRun.World C) : StagedRun.World C :=
  { w with r := { w.r with bound := Function.update w.r.bound e (some m) } }

/-- `Inner` and the invariant of the pending-query induction hold after the binding and the
`opening` of a round 1. The proof uses the cut `round1_open` of the pending-query induction and the
obligations `bind` and `opening` of the staged invariants and of the replay facts. -/
theorem inner_round1Open {answers : Answers} {pk : PublicKeyA} {w : StagedRun.World C}
    (hin : Inner answers pk .idle w.r.log w) (hinv : (hopInduction C).Inv pk .idle w.r.log (withBit false w))
    {e : LeafIndex} {m : Message} (hm : ∀ m', w.r.bound e = some m' → m' = m) {z : Option Digest × StagedRun.World C}
    (hz : z ∈ support (rightRun answers (askOpening e) (bindRight e m w))) :
    Inner answers pk .idle z.2.r.log z.2 ∧ (hopInduction C).Inv pk .idle z.2.r.log (withBit false z.2) ∧
      z.2.r.bound e = some m ∧ z.2.r.log = w.r.log := by
  obtain ⟨hrom, hagrees⟩ := rightRun_support _ (bindRight e m w) hin.agrees z hz
  have h₁ := (ReplayFacts.replayObligations pk).bind w e m hinv.1 hm
  have h₂ := (ReplayFacts.replayObligations pk).opening e _ h₁ z hrom
  obtain ⟨hcore, hb, hlog⟩ := ExposureProof.round1_open hin.logInv hinv.2 hm hrom
  have hinv' : (hopInduction C).Inv pk .idle z.2.r.log (withBit false z.2) :=
    ⟨h₂, by show ExposureProof.Core _ z.2.r.log z.2.r; rw [hlog]; exact hcore⟩
  obtain ⟨initial, hkeygen, hfamily⟩ := hin.family
  obtain ⟨⟨⟨hlogInv, hrep⟩, hfamily'⟩, hfinds⟩ := (ReplayFailed.findsObligations pk initial).opening e _
    ((ReplayFailed.findsObligations pk initial).bind w e m ⟨⟨⟨hin.logInv, hin.replay⟩, hfamily⟩, hin.findAll⟩ hm) z hrom
  have hkey : z.2.signer.key = w.signer.key := hfamily'.1.trans hfamily.1.symm
  exact ⟨⟨hagrees, hlogInv, hrep, hfinds, ⟨initial, hkey ▸ hkeygen, hfamily'⟩, (hopInduction C).content _ _ _ _ hinv'⟩,
    hinv', hb, hlog⟩

end ThresholdLeanXmss.Reduction.StagedCoupling.Round1Proof
