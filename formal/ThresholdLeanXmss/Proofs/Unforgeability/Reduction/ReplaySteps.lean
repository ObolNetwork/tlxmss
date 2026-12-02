module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.ReplayInvariant

/-!
# Each answer of `R` keeps the replay invariant

`replayObligations` gives the eight obligations of `keeps_handler` for `ReplayInv`. So the replay
invariant holds at the end of each reachable run (`replayInv_reachable`), and it gives
`findThenSign : FindThenSign C`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.ReplayFacts

open OracleComp OracleSpec DeterministicSigning
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open LeanXmssStaged (StateA AnswerA PublicKeyA answerA schemeA)
open LeanXmssStaged.CappedChain (treeReply)
open ThresholdLeanXmss.Tprf ThresholdLeanXmss.Reduction.StagedRun

variable {C : Committee}

-- A hypothesis `z ∈ support prog` used as a term makes Lean unfold the whole program otherwise.
attribute [local irreducible] MonadAttach.support

/-! ## The four requests -/

theorem replay_opening (e : LeafIndex) :
    Triple (Replay (C := C)) (askOpening e : RM C _) fun _ => Replay := by
  intro w hw z hz
  unfold askOpening at hz
  obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  rw [mem_support_runW_get] at hy
  subst hy
  dsimp only at hz
  split at hz
  · obtain rfl := eq_of_mem_support_runW_pure hz
    exact hw
  · obtain rfl := eq_of_mem_support_runW_pure hz
    exact hw
  · rename_i m _ _
    obtain ⟨⟨answer, w₁⟩, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    obtain ⟨signer, cache, hrun, hw₁⟩ := (mem_support_runW_requestA _ w _).1 hy
    dsimp only at hw₁ hrun hz
    subst hw₁
    obtain ⟨hle, -, hk⟩ := signer_run hw.keyCache hrun
    have h₁ := hw.transport signer (w.log ++ [⟨.opening e m, answer⟩]) cache hle hk
    obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    rw [mem_support_runW_modify] at hy
    subst hy
    obtain rfl := eq_of_mem_support_runW_pure hz
    exact ⟨h₁.param, h₁.keyCache, h₁.trees, h₁.finds, h₁.signs, h₁.saved, h₁.signFind⟩

theorem replay_find (e : LeafIndex) :
    Triple (Replay (C := C)) (askFind e : RM C _) fun _ => Replay := by
  intro w hw z hz
  unfold askFind at hz
  obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  rw [mem_support_runW_get] at hy
  subst hy
  dsimp only at hz
  split at hz
  · obtain rfl := eq_of_mem_support_runW_pure hz
    exact hw
  · obtain rfl := eq_of_mem_support_runW_pure hz
    exact hw
  · rename_i m hfind hbound
    have hsigns : w.r.signs e = none := by
      by_contra hne
      obtain ⟨found, hf⟩ := hw.signFind e hne
      rw [hfind] at hf
      cases hf
    obtain ⟨⟨answer, w₁⟩, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    obtain ⟨signer, cache, hrun, hw₁⟩ := (mem_support_runW_requestA _ w _).1 hy
    dsimp only at hw₁ hrun hz
    subst hw₁
    obtain ⟨hle, hres, hk⟩ := signer_run hw.keyCache hrun
    obtain ⟨rfl, hfound⟩ := find_answer hres
    have h₁ := hw.transport w.signer (w.log ++ [⟨.find e m, answer⟩]) cache hle hk
    obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    rw [mem_support_runW_modify] at hy
    subst hy
    obtain rfl := eq_of_mem_support_runW_pure hz
    refine ⟨h₁.param, h₁.keyCache, h₁.trees, fun e' found h => ?_, fun e' r d kept hf hs => ?_,
      h₁.saved, fun e' hs => ?_⟩
    · by_cases he : e' = e
      · subst he
        simp only [Function.update_self, Option.some.injEq] at h
        rcases answer with _ | (_ | _ | ⟨r, x⟩ | _) <;> simp only [Option.some.injEq, reduceCtorEq] at h
        subst h
        obtain ⟨hsb, hs⟩ := hfound r x rfl
        exact ⟨m, hbound, hsb, hs⟩
      · simp only [Function.update_of_ne he] at h
        exact h₁.finds e' found h
    · by_cases he : e' = e
      · subst he
        rw [hsigns] at hs
        cases hs
      · simp only [Function.update_of_ne he] at hf
        exact h₁.signs e' r d kept hf hs
    · by_cases he : e' = e
      · subst he
        exact (hs hsigns).elim
      · obtain ⟨found, hf⟩ := h₁.signFind e' hs
        exact ⟨found, by simp only [Function.update_of_ne he]; exact hf⟩

theorem replay_sign (e : LeafIndex) :
    Triple (fun w : StagedRun.World C => Replay w ∧ (∃ found, w.r.finds e = some (some found)) ∧
      ∃ tree, w.r.trees (Tsig.treeOf e) = some (some tree)) (askSign e : RM C _) fun _ => Replay := by
  rintro w ⟨hw, ⟨⟨r, d⟩, hfind⟩, ⟨⟨tree, seed⟩, htree⟩⟩ z hz
  unfold askSign at hz
  obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  rw [mem_support_runW_get] at hy
  subst hy
  dsimp only at hz
  split at hz
  · obtain rfl := eq_of_mem_support_runW_pure hz
    exact hw
  · obtain rfl := eq_of_mem_support_runW_pure hz
    exact hw
  rename_i m hsigns hbound
  obtain ⟨m', hb', hsb, hsearch⟩ := hw.finds e (r, d) hfind
  rw [hbound, Option.some.injEq] at hb'
  subst hb'
  obtain ⟨t₀, hbuild, hreply⟩ := hw.trees _ _ htree
  obtain ⟨top, htop⟩ := (treeReply_answer hreply).2 ⟨_, rfl⟩
  obtain ⟨⟨answer, w₁⟩, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  obtain ⟨signer, cache, hrun, hw₁⟩ := (mem_support_runW_requestA _ w _).1 hy
  dsimp only at hw₁ hrun hz
  subst hw₁
  obtain ⟨hle, hres, hk⟩ := signer_run hw.keyCache hrun
  have hr : w.signer.refuses e m = false := by simp [StateA.refuses, hsb]
  simp only [answerA, hr, Bool.false_eq_true, ite_false] at hres
  obtain ⟨⟨result, sk'⟩, hsigned, hres⟩ := hres.of_bind
  obtain ⟨rfl, -⟩ := Prod.mk.inj hres.pure_inv.symm
  have hkept := keptResolve_mono hw.keyCache hle
  obtain ⟨σ, hok, hrand, hchain⟩ :=
    sign_of_find hw.param hkept (hsearch.mono hle) (hbuild.mono hle) htop hsigned
  have hcold := cold_of_resolves hkept hsigned
  rw [hok] at hcold
  have h₁ := hw.transport signer (w.log ++ [⟨.sign e m, (result.toOption).map AnswerA.signature⟩]) cache hle hk
  obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  rw [mem_support_runW_modify] at hy
  subst hy
  obtain rfl := eq_of_mem_support_runW_pure hz
  have hanswer : signatureOf ((result.toOption).map AnswerA.signature) = some σ := by
    rw [show result = .ok σ from hok]
    rfl
  refine ⟨h₁.param, h₁.keyCache, h₁.trees, h₁.finds, fun e' r' d' kept hf hs => ?_, fun e' σ' hs => ?_,
    fun e' hs => ?_⟩
  · by_cases he : e' = e
    · subst he
      simp only [Function.update_self, Option.some.injEq, hanswer] at hs
      subst hs
      have hf' : (r', d') = (r, d) := by
        simpa only [hfind, Option.some.injEq] using hf.symm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hf'
      refine ⟨σ, rfl, hrand, ?_⟩
      show Resolves cache (chainVector signer.key e' d') σ.bottom.chainValues
      rw [hk.key]
      exact hchain
    · simp only [Function.update_of_ne he] at hs
      exact h₁.signs e' r' d' kept hf hs
  · by_cases he : e' = e
    · subst he
      simp only [Function.update_self, Option.some.injEq, hanswer] at hs
      subst hs
      refine ⟨m, hbound, ?_⟩
      show Resolves cache (cold signer.key signer.secretKey.publicParam signer.secretKey.top e' m) (.ok σ)
      rw [hk.key, hk.param, hk.top]
      exact hcold
    · simp only [Function.update_of_ne he] at hs
      exact h₁.saved e' σ' hs
  · by_cases he : e' = e
    · subst he
      exact ⟨_, hfind⟩
    · simp only [Function.update_of_ne he] at hs
      exact h₁.signFind e' hs

theorem replay_tree (pk : PublicKeyA) (b : Fin (2 ^ LAYER_HEIGHT)) :
    Triple (Replay (C := C)) (treeR pk b : RM C _) fun _ => Replay := by
  intro w hw z hz
  unfold treeR at hz
  obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  rw [mem_support_runW_get] at hy
  subst hy
  dsimp only at hz
  split at hz
  · obtain rfl := eq_of_mem_support_runW_pure hz
    exact hw
  obtain ⟨⟨answer, w₁⟩, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  obtain ⟨signer, cache, hrun, hw₁⟩ := (mem_support_runW_requestA _ w _).1 hy
  dsimp only at hw₁ hrun hz
  subst hw₁
  obtain ⟨hle, hres, hk⟩ := signer_run hw.keyCache hrun
  obtain ⟨t, hbuild, hreply⟩ :=
    LeanXmssStaged.CappedChain.tree_resolves_build (keptResolve_mono hw.keyCache hle) b answer signer hres
  have h₁ := hw.transport signer (w.log ++ [⟨.tree b, answer⟩]) cache hle hk
  have tail : ∀ (tree? : Option (Tsig.BottomTree × Digest)), tree?.map savedAnswer = answer →
      z ∈ support (runW ((modify fun st => { st with trees := Function.update st.trees b (some tree?) }) >>=
        fun _ => (pure tree? : RM C _)) { w with signer, log := w.log ++ [⟨.tree b, answer⟩], cache }) →
      Replay z.2 := by
    intro tree? hsaved hz
    obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    rw [mem_support_runW_modify] at hy
    subst hy
    obtain rfl := eq_of_mem_support_runW_pure hz
    refine ⟨h₁.param, h₁.keyCache, fun b' kept h => ?_, h₁.finds, h₁.signs, h₁.saved, h₁.signFind⟩
    by_cases hb : b' = b
    · subst hb
      simp only [Function.update_self, Option.some.injEq] at h
      subst h
      refine ⟨t, ?_, ?_⟩
      · show Resolves cache (treeComputation signer.key signer.secretKey b'.val) t
        rw [hk.key, treeComputation_congr _ _ hk.param hk.top]
        exact hbuild
      · show Resolves cache (treeReply signer.key b' t) _
        rw [hk.key, hsaved]
        exact hreply
    · simp only [Function.update_of_ne hb] at h
      exact h₁.trees b' kept h
  split at hz
  · rename_i data
    obtain ⟨⟨pads, w₃⟩, hpads, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    have hw₃ := runW_probComp _ _ _ hpads
    dsimp only at hw₃ hz
    subst hw₃
    obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    obtain rfl := eq_of_mem_support_runW_pure hy
    refine tail _ ?_ hz
    rw [Option.map_some, savedAnswer_tree]
  · rename_i hnot
    obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    obtain rfl := eq_of_mem_support_runW_pure hy
    refine tail none ?_ hz
    rcases (treeReply_answer hreply).1 with h | ⟨data, h⟩
    · exact h.symm
    · exact (hnot data h).elim

/-! ## The obligations -/

theorem triple_both {α : Type} {pk : PublicKeyA} {pre : StagedRun.World C → Prop} {m : RM C α}
    (h₁ : Triple (fun w => LogInv pk w ∧ pre w) m fun _ => LogInv pk)
    (h₂ : Triple (fun w => Replay w ∧ pre w) m fun _ => Replay) :
    Triple (fun w => ReplayInv pk w ∧ pre w) m fun _ => ReplayInv pk :=
  fun w hw z hz => ⟨h₁ w ⟨hw.1.1, hw.2⟩ z hz, h₂ w ⟨hw.1.2, hw.2⟩ z hz⟩

theorem triple_both' {α : Type} {pk : PublicKeyA} {m : RM C α}
    (h₁ : Triple (LogInv pk) m fun _ => LogInv pk) (h₂ : Triple Replay m fun _ => Replay) :
    Triple (ReplayInv pk) m fun _ => ReplayInv pk :=
  fun w hw z hz => ⟨h₁ w hw.1 z hz, h₂ w hw.2 z hz⟩

/-- The replay invariant meets the obligations. -/
theorem replayObligations (pk : PublicKeyA) : Obligations (C := C) pk (ReplayInv pk) where
  frame w w' hw hframe := ⟨(logObligations pk).frame w w' hw.1 hframe, hw.2.frame hframe⟩
  query t := triple_both' ((logObligations pk).query t) (Replay.query t)
  opening e := triple_both' ((logObligations pk).opening e) (replay_opening e)
  find e := (triple_both' (logInv_find pk e) (replay_find e)).mono (fun _ h => h.1) fun _ _ h => h
  sign e := (triple_both ((logObligations pk).sign e) ((replay_sign e).mono (fun _ h => h) fun _ _ h => h)).mono
    (fun _ h => ⟨h.1, h.2⟩) fun _ _ h => h
  tree b := fun w hw z hz => ⟨⟨((logObligations pk).tree b w hw.1 z hz).1, replay_tree pk b w hw.2 z hz⟩,
    ((logObligations pk).tree b w hw.1 z hz).2⟩
  bind w e m hw hm := ⟨(logObligations pk).bind w e m hw.1 hm, hw.2.bind e m hm⟩
  alternative w e combined seed hw hopen hne hcache :=
    ⟨(logObligations pk).alternative w e combined seed hw.1 hopen hne hcache, hw.2.alternative _⟩

/-! ## The statements -/

/-- The replay invariant holds at the end of each reachable run, with the verification and the
signature of the staged signer after the game. -/
theorem replayInv_reachable (A : Tsig.Adversary HashSpec C) (trace : StagedTrace C) (h : Reachable A trace) :
    ∃ w, ReplayInv trace.publicKey w ∧ trace.state = w.r ∧ trace.stagedLog = w.log ∧
      ∃ cache, (trace.verified, cache) ∈ support ((simulateQ HashSpec.romImpl
          (schemeA.verify trace.publicKey trace.output.message trace.output.signature)).run w.cache) ∧
        ∃ result, result ∈ support ((simulateQ HashSpec.romImpl (liftM (Internal.signWithTrials
            Unforgeability.H (w.signer.key.prf Unforgeability.H) w.signer.secretKey
            trace.forgery.signature.leafIndex trace.forgery.message (hashTrials Unforgeability.H)) :
              OracleComp (unifSpec + HashSpec) _)).run cache) ∧
          trace.canonical = result.1.1.toOption :=
  reachable_induction A (fun pk w => ReplayInv pk w) (fun keys cache sim hkeys => replayInv_start keys cache sim hkeys)
    (fun pk t => keeps_handler (replayObligations pk) t) trace h

/-- `FindThenSign`. -/
theorem findThenSign : FindThenSign C := by
  intro A trace h e found kept hfind hsign
  obtain ⟨w, ⟨-, hw⟩, hstate, -⟩ := replayInv_reachable A trace h
  rw [hstate] at hfind hsign
  obtain ⟨σ, h₁, h₂, -⟩ := hw.signs e found.1 found.2 kept hfind hsign
  exact ⟨σ, h₁, h₂⟩

end ThresholdLeanXmss.Reduction.ReplayFacts
