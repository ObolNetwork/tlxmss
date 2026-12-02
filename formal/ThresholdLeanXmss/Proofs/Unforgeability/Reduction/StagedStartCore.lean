module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedStartTop
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.ReplayKey
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedCouplingStateTargets

/-!
# The coupling of the two starts of the staged hop

`startCore` proves `StartCore C`, `startReplay` proves `StartReplay C`, and `startContract` proves
`StartContract (hopInduction C)`. Under fixed answers, coins keep the record
(`answersRun_liftProb`), and a computation of the hash has one result (`answersRun_liftM_hash`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.StagedCoupling.StartProof

open OracleComp OracleSpec ENNReal
open OracleComp.ProgramLogic.Relational
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open LeanXmssStaged (PublicKeyA StateA IdealKey schemeA sampleIdealKey)
open ThresholdLeanXmss.Tprf
open ThresholdLeanXmss.Reduction.StagedCoupling.RunCommon ThresholdLeanXmss.Reduction.StagedCoupling.ShareCommon
open Tsig (Point)

variable {C : Committee}

-- A hypothesis `z ∈ support prog` used as a term makes Lean unfold the whole program otherwise.
attribute [local irreducible] MonadAttach.support

/-! ## Runs under the answers -/

section Answers

variable (answers : Answers)

/-- A computation of the hash has one result under the answers, from an agreeing record. -/
theorem answersRun_liftM_hash {α : Type} (oa : OracleComp HashSpec α) (c : HashSpec.QueryCache)
    (hc : c.AgreesWithFn answers) :
    ∀ z ∈ support (answersRun answers (liftM oa : RomComp α) c),
      z.1 = evalWithAnswerFn answers oa ∧ z.2.AgreesWithFn answers := by
  intro z hz
  obtain ⟨next, hrun, hnext⟩ := answersRun_hash answers oa c hc
  rw [hrun, mem_support_pure_iff] at hz
  subst hz
  exact ⟨rfl, hnext⟩

end Answers

/-- Coins through the oracles of the staged game keep the staged signer and add no request. -/
theorem game_liftM_prob {α : Type} (p : ProbComp α) (s : StateA) :
    ((simulateQ gameOracle (liftM p : OracleComp StagedSpec α)).run s).run =
      (fun a => ((a, s), [])) <$> (liftM p : RomComp α) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind n k ih =>
    simp only [liftM_bind, simulateQ_bind, StateT.run_bind, WriterT.run_bind, map_bind]
    have hq : (StateT.run (simulateQ gameOracle (liftM (liftM (OracleSpec.query n) : ProbComp _) :
        OracleComp StagedSpec _)) s).run = (fun u => ((u, s), [])) <$>
          (liftM (liftM (OracleSpec.query n) : ProbComp _) : RomComp _) := by
      change (StateT.run (simulateQ gameOracle (liftM (StagedSpec.query (.inl (.inl n))) :
        OracleComp StagedSpec _)) s).run = _
      simp [gameOracle, StateT.run_monadLift, QueryImpl.ofLift]
      erw [WriterT.run_monadLift']
      simp
      rfl
    rw [hq, bind_map_left]
    refine bind_congr fun u => ?_
    rw [ih u]
    simp

/-- The staged key generation under the answers is a key of `sampleIdealKey`, its key generation
under the answers, and a run on the random oracle. -/
theorem keyGen_answers (answers : Answers) (p : (PublicKeyA × StateA) × HashSpec.QueryCache)
    (hp : p ∈ support (answersRun answers schemeA.keyGen ∅)) :
    KeygenUnder answers p.1.2.key p.1.1 p.1.2 ∧ p.2.AgreesWithFn answers ∧
      p ∈ support ((simulateQ HashSpec.romImpl schemeA.keyGen).run ∅) := by
  have hrom := answersSupport answers _ schemeA.keyGen ∅ (fun t r h => by simp at h) p hp
  refine ⟨?_, hrom.2, hrom.1⟩
  simp only [schemeA, answersRun_bind, answersRun_liftProb, mem_support_bind_iff, support_map,
    Set.mem_image] at hp
  obtain ⟨_, ⟨key, -, rfl⟩, hp⟩ := hp
  obtain ⟨h1, -⟩ := answersRun_liftM_hash answers _ ∅ (fun t r h => by simp at h) p hp
  have hkey : KeygenUnder answers key p.1.1 p.1.2 := h1.symm
  obtain ⟨_, _, -, -, hi⟩ := keyGen_fields (keygenUnder_id hkey)
  rw [hi] at hkey ⊢
  exact hkey

/-- The replay facts at the start. -/
theorem startReplay : StartReplay C := by
  intro answers z hz
  simp only [rightStart, support_map, Set.mem_image] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  simp only [startRun, answersRun_bind, mem_support_bind_iff] at hy
  obtain ⟨p, hp, x, hx, hy⟩ := hy
  simp only [game_liftM_prob, answersRun_map, answersRun_liftProb, Functor.map_map, support_map,
    Set.mem_image] at hx
  obtain ⟨sim, -, rfl⟩ := hx
  rw [answersRun_pure, mem_support_pure_iff] at hy
  subst hy
  obtain ⟨hkey, -, hrom⟩ := keyGen_answers answers p hp
  obtain ⟨⟨hlog, hreplay⟩, hfamily⟩ := ReplayKey.keyReplay_start p.1 p.2 sim hrom
  exact ⟨hlog, hreplay, p.1.2, hkey, hfamily⟩

/-! ## The coupling of the two starts -/

/-- The left start after the draws of the simulator, the key and the values of `f` at the other
points. -/
def leftTop (answers : Answers) (key : IdealKey) (rest : Point → BitVec 128) (sim : SimulatorState C) :
    ProbComp (LeftWorld C) :=
  (fun x => (⟨⟨⟨⟨key.publicParam, valueSeeds C, fun _ => ⟨0, 0, 0, 0⟩, x.1.1⟩, ∅, fun _ => none, fun _ => none⟩, [],
      none⟩, x.1.2, x.2⟩ : LeftWorld C)) <$>
    answersRun answers ((simulateQ idealImpl (Tsig.topTree (hashD C) key.publicParam (valueSeeds C))).run
      (Log.empty, ⟨key, fun _ => none, rest⟩, sim)) ∅

theorem leftStart_eq (answers : Answers) :
    leftStart (C := C) answers = (simulator C).init >>= fun sim => sampleIdealKey >>= fun key =>
      ($ᵗ (Point → BitVec 128) : ProbComp _) >>= fun rest => leftTop answers key rest sim := by
  simp only [leftStart, deferredSource, answersRun_bind, answersRun_liftProb, bind_map_left, map_bind,
    bind_assoc, leftTop, answersRun_map, bind_pure_comp, Functor.map_map]

theorem rightStart_eq (answers : Answers) :
    rightStart (C := C) answers = sampleIdealKey >>= fun key =>
      answersRun answers (liftM (LeanXmssStaged.keyGenFromIdeal Unforgeability.H key)) ∅ >>= fun p =>
        (simulator C).init >>= fun sim =>
          pure (p.1.1, (⟨RState.init sim, p.1.2, [], p.2⟩ : StagedRun.World C)) := by
  simp only [rightStart, startRun, schemeA, answersRun_bind, answersRun_liftProb, bind_map_left, answersRun_pure,
    game_liftM_prob, map_bind, bind_assoc, map_pure]

/-- A coupling with each result of a draw on the right side. -/
theorem relTriple_bind_right {α β γ : Type} {oa : ProbComp α} {ob : ProbComp β} {g : β → ProbComp γ}
    {S : RelPost α γ} (h : ∀ b ∈ support ob, RelTriple oa (g b) S) : RelTriple oa (ob >>= g) S := by
  have := relTriple_bind (fa := fun _ => oa) (fb := g)
    (relTriple_prod (oa := (pure () : ProbComp Unit)) (ob := ob) (P := fun _ => True) (Q := fun b => b ∈ support ob)
      (fun _ _ => trivial) fun b hb => hb) fun _ b hb => h b hb.2
  simpa using this

/-- A coupling with a fixed right result from a fact on the left support. -/
theorem relTriple_pure_right {α β : Type} {oa : ProbComp α} {b : β} {S : RelPost α β}
    (h : ∀ a ∈ support oa, S a b) : RelTriple oa (pure b : ProbComp β) S :=
  relTriple_post_mono (relTriple_prod (P := fun a => S a b) (Q := fun b' => b' = b) h fun _ hb => by simpa using hb)
    fun _ _ hab => hab.2 ▸ hab.1

/-- The key generation on the common completion. The left start draws the state of the simulator
before the key. The two draws are independent, so the coupling swaps them and then takes one key
and one state of the simulator on the two sides. -/
theorem startCore : StartCore C := by
  intro answers
  rw [leftStart_eq, rightStart_eq]
  refine relTriple_of_evalDistEq_left (evalDistEq_of_relTriple_eqRel relTriple_bind_bind_swap_eqRel) ?_
  refine relTriple_bind (relTriple_refl _) fun key key' hkey => ?_
  cases hkey
  refine relTriple_bind_right fun p hp => ?_
  obtain ⟨h1, -⟩ := answersRun_liftM_hash answers _ ∅ (fun t r h => by simp at h) p hp
  have hk : KeygenUnder answers key p.1.1 p.1.2 := h1.symm
  obtain ⟨hpp, -, -⟩ := fixedKey (C := C) answers key p.1.1 p.1.2 hk
  obtain ⟨_, _, -, -, hi⟩ := keyGen_fields (keygenUnder_id hk)
  refine relTriple_bind (relTriple_refl _) fun sim sim' hsim => ?_
  cases hsim
  refine relTriple_pure_right fun a ha => ?_
  simp only [mem_support_bind_iff, leftTop, support_map, Set.mem_image] at ha
  obtain ⟨rest, -, x, hx, rfl⟩ := ha
  have hagree := (answersSupport answers _ _ ∅ (fun t r h => by simp at h) x hx).2
  obtain ⟨htop, hst⟩ := (startTop (C := C) answers key p.1.1 p.1.2 rest sim ∅ (fun t r h => by simp at h) hk).2 x hx
  obtain ⟨⟨T, st⟩, c⟩ := x
  dsimp only at htop hst hagree ⊢
  subst htop hst
  refine ⟨⟨⟨?_, ?_, rfl, fun _ => rfl, fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ => rfl,
    fun _ _ h => (by cases h)⟩, hagree⟩, ⟨rfl, rfl, ⟨rfl, fun _ _ h => (by cases h)⟩, rfl, rfl⟩⟩
  · rw [hi]
  · show (⟨key.publicParam, _, _, _⟩ : Tsig.Dealer C) = ⟨p.1.1.publicKey.publicParam, _, _, _⟩
    rw [hpp]

/-- The start contract at the witness of the pending-query induction. -/
theorem startContract : StartContract (hopInduction C) :=
  startContract_of_parts startCore (startInner_of_replay startReplay)

end ThresholdLeanXmss.Reduction.StagedCoupling.StartProof
