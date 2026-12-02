module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedRound1Run

/-!
# The round-1 query of the staged hop

`round1Contract` proves `∀ i J e m, QueryContract (hopInduction C) (.inr (.round1 i J e m))` from
`SimulatorContract` and `InnerStep` at `hopInduction C`.

- After the stop, the two sides refuse.
- The guards of the two sides agree by `Synced.guard` and `Shared.bound`. A refusal changes no
  state.
- On an acceptance, the left share runs from the state with the new binding (`leftRun_round1`).
  The first `opening` gives the seed of the key, and a repeat keeps its `opening` (`open_shared`).
- `share_coupled` gives the same share on the two sides under the next log of the real identity
  (`step_eval`).
- `coupled_of_core` gives the relation after the query from `SharedAt` and `Synced`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.StagedCoupling.Round1Proof

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open LeanXmssStaged (PublicKeyA)
open ThresholdLeanXmss.Tprf ThresholdLeanXmss.Reduction.StagedRun
open ThresholdLeanXmss.Reduction.ExposureProof (withBit)
open ThresholdLeanXmss.Reduction.StagedCoupling.RunCommon ThresholdLeanXmss.Reduction.StagedCoupling.ShareCommon
open Tsig (Point)

variable {C : Committee}

-- A hypothesis `z ∈ support prog` used as a term makes Lean unfold the whole program otherwise.
attribute [local irreducible] MonadAttach.support

/-- The `opening` of an accepted round 1 is one value on the right side. `SharedAt` holds between
the left state with the new binding and the right world after it. -/
theorem open_shared {answers : Answers} {pk : PublicKeyA} {s : LeftWorld C} {w : StagedRun.World C}
    (hrel : Rel (hopInduction C) answers pk s w) {e : LeafIndex} {m : Message}
    (hm : ∀ m', w.r.bound e = some m' → m' = m) :
    ∃ v w₂, rightRun answers (askOpening e) (bindRight e m w) = pure (v, w₂) ∧
      SharedAt answers pk (bindLeft e m s) w₂ ∧ w₂.r.sim = w.r.sim ∧ w₂.r.operatorLog = w.r.operatorLog ∧
        w₂.r.alternative = w.r.alternative := by
  obtain ⟨key, dealer, bound, trees, topSeed, pads, fresh, openings⟩ := hrel.shared.1
  rcases hb : w.r.bound e with _ | m'
  · have hopen : w.r.openings e = none := hrel.pending.2.unopened e hb
    have hsigner : w.signer.bound e = none := (hrel.inner.logInv.signer e).elim id fun h => h.trans hb
    obtain ⟨next, heq, -⟩ := rightRun_askOpening_fresh answers (bindRight e m w) hrel.inner.agrees (m := m) hopen
      (by simp) hsigner
    refine ⟨_, _, heq, ⟨⟨key, dealer, ?_, trees, topSeed, pads, fresh, ?_⟩, hrel.shared.2⟩, rfl, rfl, rfl⟩
    · show Function.update s.monitor.signer.bound e (some m) = Function.update w.r.bound e (some m)
      rw [bound]
    · intro e' seed h'
      by_cases he : e' = e
      · subst he
        simp only [Function.update_self, Option.some.injEq] at h'
        exact h'.symm
      · simp only [Function.update_of_ne he] at h'
        exact openings e' seed h'
  · obtain rfl := hm m' hb
    obtain ⟨seed, hopen⟩ := hrel.pending.2.opening e m' hb
    refine ⟨_, _, rightRun_askOpening_kept answers (bindRight e m' w) hopen,
      ⟨⟨key, dealer, ?_, trees, topSeed, pads, fresh, openings⟩, hrel.shared.2⟩, rfl, rfl, rfl⟩
    show Function.update s.monitor.signer.bound e (some m') = Function.update w.r.bound e (some m')
    rw [bound]

/-- An accepted round 1 on the two sides. -/
theorem accept_coupled (hsim : SimulatorContract (hopInduction C)) {answers : Answers} {pk : PublicKeyA}
    {i : C.Party} {J : C.Quorum} {e : LeafIndex} {m : Message} {s : LeftWorld C} {w : StagedRun.World C}
    (hrel : Rel (hopInduction C) answers pk s w) (hi : i ∉ w.r.log.corrupt) (hJ : i ∈ J.1)
    (hm : ∀ m', w.r.bound e = some m' → m' = m) :
    RelTriple ((fun z => (some z.1, z.2)) <$>
        leftRun answers (liftM (shareD i J (.randomizer .bottom e) m) : MonitorM C Digest) (bindLeft e m s))
      (rightRun answers (do
        modify fun st => { st with bound := Function.update st.bound e (some m) }
        let _ ← askOpening e
        evalR i J (.randomizer .bottom e) m : RM C (Option Digest)) w)
      fun a b => a.1 = b.1 ∧ SharedAt answers pk a.2 b.2 ∧ Synced a.2 b.2 := by
  obtain ⟨v, w₂, heq, hsh₂, hsim₂, hop₂, halt₂⟩ := open_shared hrel hm
  have hz : (v, w₂) ∈ support (rightRun answers (askOpening e) (bindRight e m w)) := by
    rw [heq, support_pure]
    exact Set.mem_singleton _
  obtain ⟨hin₂, hinv₂, hb₂, hlog₂⟩ := inner_round1Open hrel.inner hrel.pending hm hz
  have hiS : i ∉ s.monitor.signer.corrupt := by
    rw [← hrel.synced.guard.1, hrel.synced.log]
    exact hi
  have hext : ∀ e' ec, s.monitor.signer.bound e' = some ec →
      Function.update s.monitor.signer.bound e (some m) e' = some ec := fun e' ec h' => by
    by_cases he : e' = e
    · subst he
      rw [hm ec (hrel.shared.1.bound ▸ h'), Function.update_self]
    · rw [Function.update_of_ne he]
      exact h'
  obtain ⟨next, hstep, hlogInv⟩ := RealIdentity.step_eval hrel.synced.guard hext hiS hJ
    (x := .randomizer .bottom e) rfl (Function.update_self _ _ _)
  have hstep₂ : w₂.r.log.step true (.eval i J (.randomizer .bottom e) m) = some next := by
    rw [hlog₂, ← hrel.synced.log]
    exact hstep
  rw [rightRun_bind, rightRun_modify, pure_bind, rightRun_bind]
  erw [heq]
  rw [pure_bind]
  refine relTriple_map_left (relTriple_post_mono (share_coupled hsim hsh₂ hin₂ hinv₂
    (hsim₂.symm ▸ hrel.synced.sim) (hlog₂.symm ▸ hrel.synced.log) ⟨e, hb₂, .inl rfl⟩ hstep₂) ?_)
  rintro a b ⟨hab, hsh, hsm, hlogA, hlogB, hmon, hr, -, -⟩
  refine ⟨hab, hsh, hsm, hlogA.trans hlogB.symm, ?_, ?_, ?_⟩
  · rw [hmon, hlogA]
    exact hlogInv
  · rw [hmon, hr]
    exact hrel.synced.operatorLog.trans hop₂.symm
  · rw [hmon, hr]
    exact hrel.synced.stop.trans halt₂.symm

/-- The body of a round 1 with no stop, on the two sides. -/
theorem body_coupled (hsim : SimulatorContract (hopInduction C)) {answers : Answers} {pk : PublicKeyA}
    (i : C.Party) (J : C.Quorum) (e : LeafIndex) (m : Message) {s : LeftWorld C} {w : StagedRun.World C}
    (hrel : Rel (hopInduction C) answers pk s w) :
    RelTriple (leftRun answers (answerMonitored pk.publicKey.publicParam (.round1 i J e m)) s)
      (rightRun answers (answerR pk (.round1 i J e m)) w)
      fun a b => a.1 = b.1 ∧ SharedAt answers pk a.2 b.2 ∧ Synced a.2 b.2 := by
  rw [leftRun_round1, answerR_round1, rightRun_bind, rightRun_get, pure_bind]
  have hcorrupt : s.monitor.signer.corrupt = w.r.log.corrupt := by
    rw [← hrel.synced.guard.1, hrel.synced.log]
  have hbound : s.monitor.signer.bound = w.r.bound := hrel.shared.1.bound
  dsimp only
  rw [hcorrupt, hbound]
  by_cases hg : i ∈ w.r.log.corrupt ∨ i ∉ J.1 ∨ (w.r.bound e).any (· ≠ m)
  · simp only [hg, ↓reduceIte]
    erw [rightRun_pure]
    exact relTriple_pure_pure ⟨rfl, hrel.shared, hrel.synced⟩
  simp only [hg, ↓reduceIte]
  have hi : i ∉ w.r.log.corrupt := fun h' => hg (.inl h')
  have hJ : i ∈ J.1 := not_not.1 fun h' => hg (.inr (.inl h'))
  have hm : ∀ m', w.r.bound e = some m' → m' = m := fun m' hm' => by
    by_contra hne
    exact hg (.inr (.inr (by simp [hm', hne])))
  exact accept_coupled hsim hrel hi hJ hm

/-- The round-1 query on `SharedAt` and `Synced`, with the stop test and the log of the
operators. -/
theorem round1_core (hsim : SimulatorContract (hopInduction C)) (answers : Answers) (pk : PublicKeyA) (i : C.Party)
    (J : C.Quorum) (e : LeafIndex) (m : Message) (s : LeftWorld C) (w : StagedRun.World C)
    (hrel : Rel (hopInduction C) answers pk s w) :
    RelTriple (leftRun answers ((ownMonitored (C := C) + operatorMonitored (C := C) pk.publicKey.publicParam)
        (.inr (.round1 i J e m))) s)
      (rightRun answers ((ownR (C := C) + operatorR (C := C) pk) (.inr (.round1 i J e m))) w)
      fun a b => a.1 = b.1 ∧ SharedAt answers pk a.2 b.2 ∧ Synced a.2 b.2 := by
  simp only [QueryImpl.add_apply_inr, operatorMonitored, operatorR]
  rw [leftRun_bind, leftRun_get, pure_bind, rightRun_bind, rightRun_get, hrel.synced.stop]
  simp only [pure_bind]
  cases halt : w.r.alternative with
  | some stop =>
    simp only [Option.isSome_some, ↓reduceIte]
    erw [leftRun_bind, leftRun_modify, pure_bind, leftRun_pure, rightRun_bind, rightRun_modify, pure_bind,
      rightRun_pure]
    exact relTriple_pure_pure ⟨rfl, append_shared_synced hrel.shared hrel.synced (.round1 i J e m) none⟩
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    erw [leftRun_bind, rightRun_bind]
    refine relTriple_bind (body_coupled hsim i J e m hrel) fun a b hab => ?_
    erw [leftRun_bind, leftRun_modify, pure_bind, leftRun_pure, rightRun_bind, rightRun_modify, pure_bind,
      rightRun_pure]
    rw [← hab.1]
    exact relTriple_pure_pure ⟨rfl, append_shared_synced hab.2.1 hab.2.2 (.round1 i J e m) a.1⟩

/-- The round-1 query of the staged hop. -/
theorem round1Contract (hsim : SimulatorContract (hopInduction C)) (hinner : InnerStep (hopInduction C)) :
    ∀ i J e m, QueryContract (hopInduction C) (.inr (.round1 i J e m)) :=
  fun i J e m answers pk =>
    coupled_of_core hinner _ fun s w hrel => round1_core hsim answers pk i J e m s w hrel

end ThresholdLeanXmss.Reduction.StagedCoupling.Round1Proof
