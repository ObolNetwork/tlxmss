module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedRound2Share

/-!
# A round 2 after the own share

`leftTail` and `rightTail` are the two sides of a round 2 after the own share. `tail_coupled`
couples them from `Mid`, the relation after the own share. Under the answers each step but the loop
of the chain shares is one value on each side.

- A commitment mismatch gives `none` on the two sides.
- A matching commitment with another combined seed sets the same stop pair on the two sides.
- With the genuine seed, the left search is the search of the staged signer
  (`signCodeword_genuine`).
  A kept failed `find` gives `none` by `FindsAll.finds`, and a new failed search gives `none` too.
- A successful search releases the operator, and the loop of chain shares runs under `Loop`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.StagedCoupling.Round2Proof

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open LeanXmssStaged (PublicKeyA StateA)
open ThresholdLeanXmss.Tprf ThresholdLeanXmss.Reduction.StagedRun
open ThresholdLeanXmss.Reduction.StagedCoupling.RunCommon ThresholdLeanXmss.Reduction.StagedCoupling.ShareCommon
open ThresholdLeanXmss.Reduction.ExposureProof (withBit)
open Tsig (Point BottomTree SignerState)

variable {C : Committee}

-- A hypothesis `z ∈ support prog` used as a term makes Lean unfold the whole program otherwise.
attribute [local irreducible] MonadAttach.support

/-! ## The two sides after the own share -/

/-- The code of `D` with the monitor after the own share of a round 2. -/
def leftTail (signer : SignerState C) (tree : BottomTree) (i : C.Party) (J : C.Quorum) (e : LeafIndex) (m : Message)
    (parts : C.Party → Digest) (own : Digest) : MonitorM C (Option (Vector (Option Digest) V)) := do
  let combined := Tsig.combine J (Function.update parts i own)
  let c ← liftM (Tsig.commitment (hashD C) signer.dealer.publicParam e combined)
  let genuine ← liftM (askB (C := C) (.value (.randomizer .bottom e)))
  if isAlternative tree.commitments[Tsig.keyOf e] c combined genuine = true then do
    modify fun st => { st with stop := some (e, combined) }
    pure none
  else
    liftM (signRound2With (hashD C) (fun x => shareD i J x m) signer.dealer.publicParam J
      tree.commitments[Tsig.keyOf e] e m (Function.update parts i own))

/-- `R` after the own share of a round 2. -/
def rightTail (pk : PublicKeyA) (tree : BottomTree) (i : C.Party) (J : C.Quorum) (e : LeafIndex) (m : Message)
    (parts : C.Party → Digest) (own : Digest) : RM C (Option (Vector (Option Digest) V)) := do
  let combined := Tsig.combine J (Function.update parts i own)
  let c ← commitmentR pk.publicKey.publicParam e combined
  if c ≠ tree.commitments[Tsig.keyOf e] then pure none else do
    let some seed ← askOpening e | pure none
    if combined ≠ seed then do
      modify fun st => { st with alternative := some (e, combined) }
      pure none
    else do
      let some (_, codeword) ← askFind e | pure none
      modify fun st => { st with released := Function.update st.released e (insert i (st.released e)) }
      let values ← HashSig.ofFnInOrder V fun l =>
        if codeword[l].val < CHAIN_LENGTH - 1 then evalR i J (.chain .bottom e l codeword[l]) m else pure none
      pure (some values)

theorem answerMonitored_round2 (publicParam : PublicParam) (i : C.Party) (J : C.Quorum) (e : LeafIndex) (m : Message)
    (parts : C.Party → Digest) :
    answerMonitored publicParam (.round2 i J e m parts) = (do
      let st := (← get).signer
      if i ∈ st.corrupt ∨ i ∉ J.1 ∨ st.bound e ≠ some m then pure none else do
        let (tree, signer) ← (Tsig.bottomOnce (hashD C) st (Tsig.treeOf e) : OracleComp (DistinguisherSpec C) _)
        modify fun st => { st with signer := signer }
        match tree with
        | none => pure none
        | some tree => do
            let own ← liftM (shareD i J (.randomizer .bottom e) m)
            leftTail signer tree i J e m parts own) :=
  rfl

theorem answerR_round2 (pk : PublicKeyA) (i : C.Party) (J : C.Quorum) (e : LeafIndex) (m : Message)
    (parts : C.Party → Digest) :
    answerR pk (.round2 i J e m parts) = (do
      let st ← get
      if i ∈ st.log.corrupt ∨ i ∉ J.1 ∨ st.bound e ≠ some m then pure none else do
        let some (tree, _) ← treeR pk (Tsig.treeOf e) | pure none
        let some own ← evalR i J (.randomizer .bottom e) m | pure none
        rightTail pk tree i J e m parts own) :=
  rfl

/-! ## The codeword search of `D` on the left side -/

/-- The commitment of `D` on the left side under the answers. -/
theorem leftRun_commitment (answers : Answers) (publicParam : PublicParam) (e : LeafIndex) (seed : Digest)
    (s : LeftWorld C) (hs : s.cache.AgreesWithFn answers) :
    ∃ next : HashSpec.QueryCache,
      leftRun answers (liftM (Tsig.commitment (hashD C) publicParam e seed) : MonitorM C Digest) s =
        pure (evalWithAnswerFn answers (LeanXmssStaged.commitment Unforgeability.H publicParam e seed),
          { s with cache := next }) ∧
        next.AgreesWithFn answers := by
  rw [commitment_hashD]
  show ∃ next, (leftHash answers (LeanXmssStaged.commitment Unforgeability.H publicParam e seed)).run s = _ ∧ _
  rw [leftHash_commitment]
  exact cacheHash_run answers _ s hs

/-- The codeword search of `D` after a commitment mismatch gives `none`. -/
theorem leftRun_signCodeword_mismatch (answers : Answers) (publicParam : PublicParam) (c : Digest) (e : LeafIndex)
    (m : Message) (seed : Digest) (s : LeftWorld C) (hs : s.cache.AgreesWithFn answers)
    (hne : evalWithAnswerFn answers (LeanXmssStaged.commitment Unforgeability.H publicParam e seed) ≠ c) :
    ∃ next : HashSpec.QueryCache,
      leftRun answers (liftM (Tsig.signCodeword (hashD C) publicParam c e m seed) : MonitorM C _) s =
        pure (none, { s with cache := next }) ∧ next.AgreesWithFn answers := by
  obtain ⟨next, hrun, hnext⟩ := leftRun_commitment answers publicParam e seed s hs
  refine ⟨next, ?_, hnext⟩
  simp only [Tsig.signCodeword, liftM_bind, leftRun_bind, hrun, pure_bind, hne, ne_eq, not_false_eq_true,
    ↓reduceIte, liftM_pure, leftRun_pure]

/-- The codeword search of `D` with the genuine seed is the search of the staged signer. -/
theorem leftRun_signCodeword_genuine (answers : Answers) (st : StateA) (c : Digest) (e : LeafIndex) (m : Message)
    (s : LeftWorld C) (hs : s.cache.AgreesWithFn answers)
    (hc : evalWithAnswerFn answers
      (LeanXmssStaged.commitment Unforgeability.H st.key.publicParam e (st.key.seed .bottom e)) = c) :
    ∃ next : HashSpec.QueryCache,
      leftRun answers (liftM (Tsig.signCodeword (hashD C) st.key.publicParam c e m (st.key.seed .bottom e)) :
        MonitorM C _) s =
        pure (evalWithAnswerFn answers (LeanXmssStaged.search Unforgeability.H st e m), { s with cache := next }) ∧
        next.AgreesWithFn answers := by
  obtain ⟨next, hrun, hnext⟩ := leftRun_commitment answers st.key.publicParam e (st.key.seed .bottom e) s hs
  obtain ⟨last, hlast, hagrees⟩ := cacheHash_run answers (LeanXmssStaged.search Unforgeability.H st e m)
    { s with cache := next } hnext
  refine ⟨last, ?_, hagrees⟩
  rw [signCodeword_genuine, liftM_bind, leftRun_bind, hrun, pure_bind, hc]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, search_hashD]
  rw [← leftHash_search] at hlast
  exact hlast

/-- The round 2 of `D` is its codeword search, then the loop of its chain shares. -/
theorem leftRun_signRound2With (answers : Answers) (share : Point → OracleComp (DistinguisherSpec C) Digest)
    (publicParam : PublicParam) (J : C.Quorum) (c : Digest) (e : LeafIndex) (m : Message) (parts : C.Party → Digest)
    (s : LeftWorld C) :
    leftRun answers (liftM (signRound2With (hashD C) share publicParam J c e m parts) : MonitorM C _) s =
      leftRun answers
        (liftM (Tsig.signCodeword (hashD C) publicParam c e m (Tsig.combine J parts)) : MonitorM C _) s >>=
        fun z => match z.1 with
          | none => pure (none, z.2)
          | some (_, x) => leftRun answers (HashSig.ofFnInOrder V fun l =>
              if x[l].val < CHAIN_LENGTH - 1 then some <$> (liftM (share (.chain .bottom e l x[l])) : MonitorM C Digest)
              else pure none) z.2 >>= fun y => pure (some y.1, y.2) := by
  simp only [signRound2With, liftM_bind, leftRun_bind]
  refine bind_congr fun z => ?_
  rcases z with ⟨_ | ⟨r, x⟩, s'⟩
  · simp [leftRun_pure]
  · dsimp only
    have hmap := HashSig.ofFnInOrder_map_monad (m := OracleComp (DistinguisherSpec C)) (n := MonitorM C)
      (fun {β} (oa : OracleComp (DistinguisherSpec C) β) => (liftM oa : MonitorM C β)) (fun b => liftM_pure b)
      (fun x f => liftM_bind x f) V fun l =>
        if x[l].val < CHAIN_LENGTH - 1 then some <$> share (.chain .bottom e l x[l]) else pure none
    beta_reduce at hmap
    rw [liftM_bind, leftRun_bind, hmap]
    refine congrArg₂ _ (congrArg₂ _ (congrArg _ (funext fun l => ?_)) rfl) (funext fun y => ?_)
    · split_ifs <;> simp [liftM_map]
    · simp [leftRun_pure]

/-! ## The loop of chain shares -/

/-- The relation in the loop of the chain shares of a round 2 of `i` at `e` and `m`, with the
codeword of the search. -/
structure Loop (answers : Answers) (pk : PublicKeyA) (i : C.Party) (J : C.Quorum) (e : LeafIndex) (m : Message)
    (codeword : Vector (Fin CHAIN_LENGTH) V) (s : LeftWorld C) (w : StagedRun.World C) : Prop where
  shared : SharedAt answers pk s w
  synced : Synced s w
  inner : Inner answers pk (.release i e m) w.r.log w
  inv : (hopInduction C).Inv pk (.release i e m) w.r.log (withBit false w)
  bound : w.r.bound e = some m
  find : ∃ r, w.r.finds e = some (some (r, codeword))
  tree : ∃ tree, w.r.trees (Tsig.treeOf e) = some (some tree)
  released : i ∈ w.r.released e
  honest : i ∉ s.monitor.signer.corrupt
  member : i ∈ J.1

/-- One chain share of the loop on the two sides. -/
theorem loop_step (hsim : SimulatorContract (hopInduction C)) {answers : Answers} {pk : PublicKeyA} {i : C.Party}
    {J : C.Quorum} {e : LeafIndex} {m : Message} {codeword : Vector (Fin CHAIN_LENGTH) V} (l : Fin V)
    (s : LeftWorld C) (w : StagedRun.World C) (h : Loop answers pk i J e m codeword s w) :
    RelTriple (leftRun answers (if codeword[l].val < CHAIN_LENGTH - 1 then
        some <$> (liftM (shareD i J (.chain .bottom e l codeword[l]) m) : MonitorM C Digest) else pure none) s)
      (rightRun answers (if codeword[l].val < CHAIN_LENGTH - 1 then evalR i J (.chain .bottom e l codeword[l]) m
        else pure none) w)
      fun a b => a.1 = b.1 ∧ Loop answers pk i J e m codeword a.2 b.2 := by
  split_ifs with hlt
  · obtain ⟨next, hstep, hlogInv⟩ := RealIdentity.step_eval h.synced.guard (fun _ _ hb => hb) h.honest h.member
      (x := .chain .bottom e l codeword[l]) rfl (by rw [h.shared.1.bound]; exact h.bound)
    have hstep' : w.r.log.step true (.eval i J (.chain .bottom e l codeword[l]) m) = some next := by
      rw [← h.synced.log]
      exact hstep
    obtain ⟨r, hf⟩ := h.find
    obtain ⟨tree, ht⟩ := h.tree
    have hok : ExposureProof.ShareOk (.release i e m) w.r i (.chain .bottom e l codeword[l]) m :=
      ⟨e, h.bound, .inr ⟨l, codeword[l], rfl, ⟨(r, codeword), tree, hf, rfl, hlt, ht⟩, by simp [Pending.signers],
        h.released⟩⟩
    rw [leftRun_map]
    refine relTriple_map_left (relTriple_post_mono
      (share_coupled hsim h.shared h.inner h.inv h.synced.sim h.synced.log hok hstep') ?_)
    rintro a b ⟨hab, hsh, hsm, hlogA, hlogB, hmon, hr, hin, hinv⟩
    refine ⟨hab, hsh, ⟨hsm, hlogA.trans hlogB.symm, ?_, ?_, ?_⟩, by rw [hlogB]; exact hin, by rw [hlogB]; exact hinv,
      by rw [hr]; exact h.bound, ⟨r, by rw [hr]; exact hf⟩, ⟨tree, by rw [hr]; exact ht⟩, by rw [hr]; exact h.released,
      by rw [hmon]; exact h.honest, h.member⟩
    · rw [hmon, hlogA]
      exact hlogInv
    · rw [hmon, hr]
      exact h.synced.operatorLog
    · rw [hmon, hr]
      exact h.synced.stop
  · rw [leftRun_pure, rightRun_pure]
    exact relTriple_pure_pure ⟨rfl, h⟩

/-! ## The end of a round 2 -/

/-- The post of the body of a query before the log of the operators, namely the same reply,
`SharedAt` and `Synced`. -/
abbrev Done (answers : Answers) (pk : PublicKeyA) {α : Type} (a : α × LeftWorld C) (b : α × StagedRun.World C) : Prop :=
  a.1 = b.1 ∧ SharedAt answers pk a.2 b.2 ∧ Synced a.2 b.2

theorem shared_congr {pk : PublicKeyA} {s s' : LeftWorld C} {w w' : StagedRun.World C} (h : Shared pk s w)
    (hmon : s'.monitor.signer = s.monitor.signer) (htable : s'.table = s.table) (hbound : w'.r.bound = w.r.bound)
    (htrees : w'.r.trees = w.r.trees) (hopen : w'.r.openings = w.r.openings) (hkey : w'.signer.key = w.signer.key) :
    Shared pk s' w' := by
  obtain ⟨key, dealer, bound, trees, topSeed, pads, fresh, openings⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [hmon, htable, hbound, htrees, hopen, hkey] <;> assumption

theorem synced_congr {s s' : LeftWorld C} {w w' : StagedRun.World C} (h : Synced s w)
    (hmon : s'.monitor = s.monitor) (hideal : s'.ideal = s.ideal) (hsim : w'.r.sim = w.r.sim)
    (hlog : w'.r.log = w.r.log) (hop : w'.r.operatorLog = w.r.operatorLog) (halt : w'.r.alternative = w.r.alternative) :
    Synced s' w' := by
  obtain ⟨sim, log, guard, op, stop⟩ := h
  exact ⟨by simp only [LeftWorld.sim, hideal, hsim]; exact sim, by simp only [LeftWorld.log, hideal, hlog]; exact log,
    by simp only [hmon, LeftWorld.log, hideal]; exact guard, by rw [hmon, hop]; exact op,
    by rw [hmon, halt]; exact stop⟩

/-- A successful search releases the operator on the right side, and the loop of the chain shares
gives the same values on the two sides. -/
theorem release_coupled (hsim : SimulatorContract (hopInduction C)) {answers : Answers} {pk : PublicKeyA}
    {i : C.Party} {J : C.Quorum} {e : LeafIndex} {m : Message} {r : Randomizer} {codeword : Vector (Fin CHAIN_LENGTH) V}
    {s : LeftWorld C} {w : StagedRun.World C} (hshared : SharedAt answers pk s w) (hsynced : Synced s w)
    (hin : Inner answers pk .idle w.r.log w) (hinv : (hopInduction C).Inv pk .idle w.r.log (withBit false w))
    (hbound : w.r.bound e = some m) (hfind : w.r.finds e = some (some (r, codeword)))
    (htree : ∃ tree, w.r.trees (Tsig.treeOf e) = some (some tree)) (honest : i ∉ s.monitor.signer.corrupt)
    (hmember : i ∈ J.1) :
    RelTriple (leftRun answers (HashSig.ofFnInOrder V fun l => if codeword[l].val < CHAIN_LENGTH - 1 then
        some <$> (liftM (shareD i J (.chain .bottom e l codeword[l]) m) : MonitorM C Digest) else pure none) s >>=
          fun y => pure (some y.1, y.2))
      (rightRun answers (do
        modify fun st => { st with released := Function.update st.released e (insert i (st.released e)) }
        let values ← HashSig.ofFnInOrder V fun l =>
          if codeword[l].val < CHAIN_LENGTH - 1 then evalR i J (.chain .bottom e l codeword[l]) m else pure none
        pure (some values)) w)
      (Done answers pk) := by
  rw [rightRun_bind, rightRun_modify, pure_bind, rightRun_bind]
  set w₃ : StagedRun.World C :=
    { w with r := { w.r with released := Function.update w.r.released e (insert i (w.r.released e)) } }
  have hinv₃ : (hopInduction C).Inv pk (.release i e m) w₃.r.log (withBit false w₃) :=
    ExposureProof.innerCuts.releaseEntry pk w.r.log (withBit false w) i e m _ hinv fun e' => by
      show w.r.released e' ⊆ _
      by_cases he : e' = e
      · subst he
        simp
      · simp [Function.update_of_ne he]
  have hloop : Loop answers pk i J e m codeword s w₃ :=
    ⟨⟨shared_congr hshared.1 rfl rfl rfl rfl rfl rfl, hshared.2⟩, synced_congr hsynced rfl rfl rfl rfl rfl rfl,
      inner_frame hin ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hinv₃, hinv₃, hbound, ⟨r, hfind⟩,
      htree, by simp [w₃], honest, hmember⟩
  refine relTriple_bind (ofFnInOrder_coupled V _ _ (fun l s' w' h => loop_step hsim l s' w' h) s w₃ hloop)
    fun a b hab => ?_
  rw [rightRun_pure]
  exact relTriple_pure_pure ⟨by rw [hab.1], hab.2.shared, hab.2.synced⟩

end ThresholdLeanXmss.Reduction.StagedCoupling.Round2Proof
