module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedRound2Tail

/-!
# The round-2 query of the staged hop

`round2Contract` proves `QueryContract (hopInduction C) (.inr (.round2 i J e m parts))` for all
`i J e m parts`, from `BottomContract`, `SimulatorContract` and `InnerStep` at `hopInduction C`.

- After the stop, the two sides refuse.
- The guards of the two sides agree by `Synced.guard` and `Shared.bound`.
- `BottomContract` gives the same optional tree, and `share_coupled` the same own share.
- `tail_coupled` covers the rest from `Mid`, the relation after the own share.
- `coupled_of_core` gives the relation after the query from `SharedAt` and `Synced`.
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

/-- The relation after the own share of a round 2 of `i` at `e` and `m`, with the signer of `D`
after the tree and the tree. -/
structure Mid (answers : Answers) (pk : PublicKeyA) (signer : SignerState C) (tree : BottomTree) (i : C.Party)
    (J : C.Quorum) (e : LeafIndex) (m : Message) (s : LeftWorld C) (w : StagedRun.World C) : Prop where
  shared : SharedAt answers pk s w
  synced : Synced s w
  inner : Inner answers pk .idle w.r.log w
  inv : (hopInduction C).Inv pk .idle w.r.log (withBit false w)
  signer : s.monitor.signer = signer
  tree : ∃ seed, w.r.trees (Tsig.treeOf e) = some (some (tree, seed))
  bound : w.r.bound e = some m
  honest : i ∉ s.monitor.signer.corrupt
  member : i ∈ J.1

/-- A round 2 after the own share on the two sides. -/
theorem tail_coupled (hsim : SimulatorContract (hopInduction C)) {answers : Answers} {pk : PublicKeyA}
    {signer : SignerState C} {tree : BottomTree} {i : C.Party} {J : C.Quorum} {e : LeafIndex} {m : Message}
    (parts : C.Party → Digest) (own : Digest) {s : LeftWorld C} {w : StagedRun.World C}
    (h : Mid answers pk signer tree i J e m s w) :
    RelTriple (leftRun answers (leftTail signer tree i J e m parts own) s)
      (rightRun answers (rightTail pk tree i J e m parts own) w) (Done answers pk) := by
  have hP : signer.dealer.publicParam = pk.publicKey.publicParam := by
    rw [← h.signer, h.shared.1.dealer]
    rfl
  obtain ⟨initial, hkeygen, -⟩ := h.inner.family
  have hkeyP : pk.publicKey.publicParam = w.signer.key.publicParam := keygen_publicParam hkeygen
  obtain ⟨cL, hcL, hcLa⟩ := leftRun_commitment answers pk.publicKey.publicParam e
    (Tsig.combine J (Function.update parts i own)) s h.shared.2
  obtain ⟨cR, hcR, hcRa⟩ := rightRun_commitmentR answers pk.publicKey.publicParam e
    (Tsig.combine J (Function.update parts i own)) w h.inner.agrees
  have hz : (evalWithAnswerFn answers (LeanXmssStaged.commitment Unforgeability.H pk.publicKey.publicParam e
      (Tsig.combine J (Function.update parts i own))), ({ w with cache := cR } : StagedRun.World C)) ∈
      support (rightRun answers
        (commitmentR pk.publicKey.publicParam e (Tsig.combine J (Function.update parts i own))) w) := by
    rw [hcR]
    simp
  obtain ⟨hin₁, hinv₁⟩ := inner_commitmentR h.inner h.inv _ _ _ hz rfl
  unfold leftTail rightTail
  rw [hP]
  simp only [leftRun_bind, hcL, pure_bind, rightRun_bind, hcR]
  erw [leftRun_seed, pure_bind]
  dsimp only at hin₁ hinv₁ ⊢
  generalize hcv : evalWithAnswerFn answers (LeanXmssStaged.commitment Unforgeability.H pk.publicKey.publicParam e
    (Tsig.combine J (Function.update parts i own))) = cv
  have hshared₁ : Shared pk ({ s with cache := cL } : LeftWorld C) ({ w with cache := cR } : StagedRun.World C) :=
    shared_congr h.shared.1 rfl rfl rfl rfl rfl rfl
  have hsynced₁ : Synced ({ s with cache := cL } : LeftWorld C) ({ w with cache := cR } : StagedRun.World C) :=
    synced_congr h.synced rfl rfl rfl rfl rfl rfl
  by_cases hc : cv = tree.commitments[Tsig.keyOf e]
  · obtain ⟨seed, hopen⟩ := h.inv.2.opening e m h.bound
    have hseed : seed = w.signer.key.seed .bottom e := h.shared.1.openings e seed hopen
    have hgenuine : s.table.key.seed .bottom e = seed := by rw [hseed, h.shared.1.key]
    simp only [ne_eq, hc, not_true_eq_false, ↓reduceIte]
    rw [rightRun_bind,
      rightRun_askOpening_kept answers _ (show ({ w with cache := cR } : StagedRun.World C).r.openings e =
        some (some seed) from hopen), pure_bind]
    dsimp only
    have htab : ({ s with cache := cL } : LeftWorld C).table.key.seed .bottom e = seed := hgenuine
    by_cases hg : Tsig.combine J (Function.update parts i own) = seed
    · -- The genuine seed.
      simp only [htab, hg, isAlternative, ne_eq, not_true_eq_false, and_false, decide_false, Bool.false_eq_true,
        ↓reduceIte]
      rw [leftRun_signRound2With, hg, hseed, hkeyP]
      have hc' : evalWithAnswerFn answers (LeanXmssStaged.commitment Unforgeability.H w.signer.key.publicParam e
          (w.signer.key.seed .bottom e)) = tree.commitments[Tsig.keyOf e] := by
        rw [← hkeyP, ← hseed, ← hg, hcv, hc]
      obtain ⟨c₂, hsc, hc₂a⟩ :=
        leftRun_signCodeword_genuine answers w.signer _ e m ({ s with cache := cL } : LeftWorld C) hcLa hc'
      rw [hsc, pure_bind]
      have hdone : ∀ (c : HashSpec.QueryCache) (w' : StagedRun.World C), c.AgreesWithFn answers →
          w'.r.bound = w.r.bound → w'.r.trees = w.r.trees → w'.r.openings = w.r.openings → w'.signer = w.signer →
          w'.r.sim = w.r.sim → w'.r.log = w.r.log → w'.r.operatorLog = w.r.operatorLog →
          w'.r.alternative = w.r.alternative →
            Done answers pk ((none : Option (Vector (Option Digest) V)), ({ s with cache := c } : LeftWorld C))
              (none, w') := fun c w' hca hb ht ho hsg hsm hl hop ha =>
        ⟨rfl, ⟨shared_congr h.shared.1 rfl rfl hb ht ho (by rw [hsg]), hca⟩,
          synced_congr h.synced rfl rfl hsm hl hop ha⟩
      cases hf : w.r.finds e with
      | some found =>
        have hv : evalWithAnswerFn answers (LeanXmssStaged.search Unforgeability.H w.signer e m) = found := by
          obtain ⟨m', hm', -, hres⟩ := h.inner.findAll.finds e found hf
          rw [h.bound, Option.some.injEq] at hm'
          subst hm'
          exact hres.eval answers fun _ _ hx => h.inner.agrees hx
        rw [hv, rightRun_bind, rightRun_askFind_kept answers _
          (show ({ w with cache := cR } : StagedRun.World C).r.finds e = some found from hf), pure_bind]
        rcases found with _ | ⟨r, codeword⟩
        · -- The kept failed search.
          rw [rightRun_pure]
          exact relTriple_pure_pure (hdone c₂ _ hc₂a rfl rfl rfl rfl rfl rfl rfl rfl)
        · exact release_coupled hsim ⟨shared_congr hshared₁ rfl rfl rfl rfl rfl rfl, hc₂a⟩
            (synced_congr hsynced₁ rfl rfl rfl rfl rfl rfl) hin₁ hinv₁ h.bound hf
            ⟨_, h.tree.choose_spec⟩ h.honest h.member
      | none =>
        have hsigner : w.signer.bound e = some m := by rw [h.inner.opened e seed hopen, h.bound]
        obtain ⟨c₃, hfr, hc₃a⟩ := rightRun_askFind_new answers ({ w with cache := cR }) hcRa hf h.bound hsigner
        obtain ⟨hin₂, hinv₂⟩ := inner_askFind hin₁ hinv₁ hopen (by rw [hfr, support_pure]; exact Set.mem_singleton _)
        rw [rightRun_bind, hfr, pure_bind]
        dsimp only at hin₂ hinv₂
        generalize evalWithAnswerFn answers (LeanXmssStaged.search Unforgeability.H w.signer e m) = v at hin₂ hinv₂ ⊢
        rcases v with _ | ⟨r, codeword⟩
        · -- The new failed search.
          rw [rightRun_pure]
          exact relTriple_pure_pure (hdone c₂ _ hc₂a rfl rfl rfl rfl rfl rfl rfl rfl)
        · exact release_coupled hsim (r := r) (codeword := codeword)
            ⟨shared_congr hshared₁ rfl rfl rfl rfl rfl rfl, hc₂a⟩
            (synced_congr hsynced₁ rfl rfl rfl rfl rfl rfl) hin₂ hinv₂ h.bound (by simp)
            ⟨_, h.tree.choose_spec⟩ h.honest h.member
    · -- The alternative opening.
      simp only [htab, isAlternative, ne_eq, hg, not_false_eq_true, and_self, decide_true, ↓reduceIte]
      rw [leftRun_bind, leftRun_modify, pure_bind, leftRun_pure, rightRun_bind, rightRun_modify, pure_bind,
        rightRun_pure]
      exact relTriple_pure_pure ⟨rfl, ⟨shared_congr hshared₁ rfl rfl rfl rfl rfl rfl, hcLa⟩,
        ⟨hsynced₁.sim, hsynced₁.log, hsynced₁.guard, hsynced₁.operatorLog, rfl⟩⟩
  · -- The commitment mismatch.
    simp only [isAlternative, hc, false_and, decide_false, Bool.false_eq_true, ↓reduceIte, ne_eq, not_false_eq_true]
    rw [leftRun_signRound2With]
    obtain ⟨c₂, hsc, hc₂a⟩ := leftRun_signCodeword_mismatch answers pk.publicKey.publicParam
      tree.commitments[Tsig.keyOf e] e m (Tsig.combine J (Function.update parts i own))
      ({ s with cache := cL } : LeftWorld C) hcLa
      (by rw [hcv]; exact hc)
    rw [hsc, pure_bind, rightRun_pure]
    exact relTriple_pure_pure ⟨rfl, ⟨shared_congr hshared₁ rfl rfl rfl rfl rfl rfl, hc₂a⟩,
      synced_congr hsynced₁ rfl rfl rfl rfl rfl rfl⟩

/-! ## The whole round 2 -/

/-- The bottom tree of `D` inside a round 2 is `bottomMonitored`. -/
theorem leftRun_bottom (answers : Answers) {β : Type} (b : Fin (2 ^ LAYER_HEIGHT))
    (K : Option BottomTree → SignerState C → MonitorM C β) (s : LeftWorld C) :
    leftRun answers (liftM (Tsig.bottomOnce (hashD C) s.monitor.signer b) >>= fun p =>
      (modify fun st => { st with signer := p.2 }) >>= fun _ => K p.1 p.2 : MonitorM C β) s =
      leftRun answers (bottomMonitored b) s >>= fun z => leftRun answers (K z.1 z.2.monitor.signer) z.2 := by
  simp only [bottomMonitored, leftRun_bind, leftRun_get, pure_bind, bind_assoc]
  refine bind_congr fun p => ?_
  rcases p with ⟨⟨tree, signer⟩, s'⟩
  simp [leftRun_modify, leftRun_pure]

/-- The body of a round 2 with no stop, on the two sides. -/
theorem body_coupled (hbottom : BottomContract (hopInduction C)) (hsim : SimulatorContract (hopInduction C))
    {answers : Answers} {pk : PublicKeyA} (i : C.Party) (J : C.Quorum) (e : LeafIndex) (m : Message)
    (parts : C.Party → Digest) {s : LeftWorld C} {w : StagedRun.World C} (hrel : Rel (hopInduction C) answers pk s w) :
    RelTriple (leftRun answers (answerMonitored pk.publicKey.publicParam (.round2 i J e m parts)) s)
      (rightRun answers (answerR pk (.round2 i J e m parts)) w) (Done answers pk) := by
  rw [answerMonitored_round2, answerR_round2, leftRun_bind, leftRun_get, pure_bind, rightRun_bind, rightRun_get,
    pure_bind]
  have hcorrupt : s.monitor.signer.corrupt = w.r.log.corrupt := by
    rw [← hrel.synced.guard.1, hrel.synced.log]
  have hbound : s.monitor.signer.bound = w.r.bound := hrel.shared.1.bound
  dsimp only
  rw [hcorrupt, hbound]
  by_cases hg : i ∈ w.r.log.corrupt ∨ i ∉ J.1 ∨ w.r.bound e ≠ some m
  · simp only [hg, ↓reduceIte]
    erw [leftRun_pure, rightRun_pure]
    exact relTriple_pure_pure ⟨rfl, hrel.shared, hrel.synced⟩
  simp only [hg, ↓reduceIte]
  have hi : i ∉ w.r.log.corrupt := fun h' => hg (.inl h')
  have hJ : i ∈ J.1 := not_not.1 fun h' => hg (.inr (.inl h'))
  have hb : w.r.bound e = some m := not_not.1 fun h' => hg (.inr (.inr h'))
  erw [leftRun_bottom answers (Tsig.treeOf e) (fun tree signer => match tree with
    | none => pure none
    | some tree => do
        let own ← liftM (shareD i J (.randomizer .bottom e) m)
        leftTail signer tree i J e m parts own : Option BottomTree → SignerState C → MonitorM C _) s]
  erw [rightRun_bind]
  refine relTriple_bind (relTriple_and_support (hbottom answers pk (Tsig.treeOf e) s w hrel)) fun x y hxy => ?_
  obtain ⟨⟨htree, hrel'⟩, -, hy⟩ := hxy
  obtain ⟨hrom, -⟩ := rightRun_support _ w hrel.inner.agrees y hy
  obtain ⟨-, hlogY, hboundY, htreesY⟩ := ExposureProof.treeR_inv hrel.pending (Tsig.treeOf e) false hrom
  rcases hyt : y.1 with _ | ⟨tree, seed⟩
  · rw [hyt] at htree
    rw [htree]
    dsimp only
    erw [leftRun_pure, rightRun_pure]
    exact relTriple_pure_pure ⟨rfl, hrel'.shared, hrel'.synced⟩
  rw [hyt] at htree htreesY
  rw [htree, Option.map_some]
  dsimp only
  have hbY : y.2.r.bound e = some m := by rw [hboundY]; exact hb
  have hlogX : x.2.log = w.r.log := by rw [hrel'.synced.log, hlogY]
  have hiX : i ∉ x.2.monitor.signer.corrupt := by rw [← hrel'.synced.guard.1, hlogX]; exact hi
  obtain ⟨next, hstep, hlogInv⟩ := RealIdentity.step_eval hrel'.synced.guard (fun _ _ h' => h') hiX hJ
    (x := .randomizer .bottom e) rfl (by rw [hrel'.shared.1.bound]; exact hbY)
  have hstep' : y.2.r.log.step true (.eval i J (.randomizer .bottom e) m) = some next := by
    rw [← hrel'.synced.log]
    exact hstep
  rw [leftRun_bind, rightRun_bind]
  refine relTriple_bind (share_coupled hsim hrel'.shared hrel'.inner hrel'.pending hrel'.synced.sim hrel'.synced.log
    ⟨e, hbY, .inl rfl⟩ hstep') fun a b hab => ?_
  obtain ⟨hab1, hsh, hsm, hlogA, hlogB, hmon, hr, hin, hinv⟩ := hab
  rw [← hab1]
  dsimp only
  exact tail_coupled hsim parts a.1 ⟨hsh, ⟨hsm, hlogA.trans hlogB.symm, by rw [hmon, hlogA]; exact hlogInv,
    by rw [hmon, hr]; exact hrel'.synced.operatorLog, by rw [hmon, hr]; exact hrel'.synced.stop⟩,
    by rw [hlogB]; exact hin, by rw [hlogB]; exact hinv, by rw [hmon], ⟨seed, by rw [hr]; exact htreesY⟩,
    by rw [hr]; exact hbY, by rw [hmon]; exact hiX, hJ⟩

/-- The round-2 query on `SharedAt` and `Synced`, with the stop test and the log of the
operators. -/
theorem round2_core (hbottom : BottomContract (hopInduction C)) (hsim : SimulatorContract (hopInduction C))
    (answers : Answers) (pk : PublicKeyA) (i : C.Party) (J : C.Quorum) (e : LeafIndex) (m : Message)
    (parts : C.Party → Digest) (s : LeftWorld C) (w : StagedRun.World C) (hrel : Rel (hopInduction C) answers pk s w) :
    RelTriple (leftRun answers ((ownMonitored (C := C) + operatorMonitored (C := C) pk.publicKey.publicParam)
        (.inr (.round2 i J e m parts))) s)
      (rightRun answers ((ownR (C := C) + operatorR (C := C) pk) (.inr (.round2 i J e m parts))) w)
      fun a b => a.1 = b.1 ∧ SharedAt answers pk a.2 b.2 ∧ Synced a.2 b.2 := by
  simp only [QueryImpl.add_apply_inr, operatorMonitored, operatorR]
  rw [leftRun_bind, leftRun_get, pure_bind, rightRun_bind, rightRun_get, hrel.synced.stop]
  simp only [pure_bind]
  cases halt : w.r.alternative with
  | some stop =>
    simp only [Option.isSome_some, ↓reduceIte]
    erw [leftRun_bind, leftRun_modify, pure_bind, leftRun_pure, rightRun_bind, rightRun_modify, pure_bind,
      rightRun_pure]
    exact relTriple_pure_pure ⟨rfl, append_shared_synced hrel.shared hrel.synced (.round2 i J e m parts) none⟩
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    erw [leftRun_bind, rightRun_bind]
    refine relTriple_bind (body_coupled hbottom hsim i J e m parts hrel) fun a b hab => ?_
    erw [leftRun_bind, leftRun_modify, pure_bind, leftRun_pure, rightRun_bind, rightRun_modify, pure_bind,
      rightRun_pure]
    rw [← hab.1]
    exact relTriple_pure_pure ⟨rfl, append_shared_synced hab.2.1 hab.2.2 (.round2 i J e m parts) a.1⟩

/-- The round-2 query of the staged hop. -/
theorem round2Contract (hbottom : BottomContract (hopInduction C)) (hsim : SimulatorContract (hopInduction C))
    (hinner : InnerStep (hopInduction C)) :
    ∀ i J e m parts, QueryContract (hopInduction C) (.inr (.round2 i J e m parts)) :=
  fun i J e m parts answers pk =>
    coupled_of_core hinner _ fun s w hrel => round2_core hbottom hsim answers pk i J e m parts s w hrel

end ThresholdLeanXmss.Reduction.StagedCoupling.Round2Proof
