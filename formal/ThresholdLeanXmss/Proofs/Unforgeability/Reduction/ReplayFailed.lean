module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.ReplaySteps

/-!
# The replay of each saved `find`, also of a failed search

`FindsAll w` says that each saved result of `find`, also `none`, is the whole result of the search
of the bound message. Each answer of `R` keeps `FindsAll`, and `ReplayFailedRun.lean` gives the
reachable form.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.ReplayFailed

open OracleComp OracleSpec DeterministicSigning
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open LeanXmssStaged (StateA AnswerA answerA search)
open ThresholdLeanXmss.Tprf ThresholdLeanXmss.Reduction.StagedRun ThresholdLeanXmss.Reduction.ReplayFacts

variable {C : Committee}

-- A hypothesis `z ∈ support prog` used as a term makes Lean unfold the whole program otherwise.
attribute [local irreducible] MonadAttach.support

/-- The replay of each saved `find`. Each saved result, also `none`, is the whole result of the
search of the bound message, fixed by the cache, with the staged signer bound to that message. -/
structure FindsAll (w : StagedRun.World C) : Prop where
  /-- A successful `opening` binds the staged signer to the bound message of `R`. -/
  opened : ∀ e seed, w.r.openings e = some (some seed) → ∃ m, w.r.bound e = some m ∧ w.signer.bound e = some m
  /-- Each saved `find` is an executed search. -/
  finds : ∀ e o, w.r.finds e = some o → ∃ m, w.r.bound e = some m ∧ w.signer.bound e = some m ∧
    Resolves w.cache (search Unforgeability.H w.signer e m) o

theorem FindsAll.opened_eq {w : StagedRun.World C} (hw : FindsAll w) (e : LeafIndex) (seed : Digest)
    (h : w.r.openings e = some (some seed)) : w.signer.bound e = w.r.bound e := by
  obtain ⟨m, hb, hsb⟩ := hw.opened e seed h
  rw [hb, hsb]

/-! ## Changes of the world -/

theorem FindsAll.transport {w : StagedRun.World C} (hw : FindsAll w) (signer : StateA) (log : StagedLog)
    (cache : HashSpec.QueryCache) (hle : w.cache ≤ cache) (hk : SignerKeeps w.signer signer cache) :
    FindsAll { w with signer, log, cache } where
  opened e seed h := by
    obtain ⟨m, hb, hsb⟩ := hw.opened e seed h
    exact ⟨m, hb, hk.bound e m hsb⟩
  finds e o h := by
    obtain ⟨m, hb, hsb, hs⟩ := hw.finds e o h
    refine ⟨m, hb, hk.bound e m hsb, ?_⟩
    show Resolves cache (search Unforgeability.H signer e m) o
    rw [search_congr hk.key]
    exact hs.mono hle

theorem FindsAll.frame {w w' : StagedRun.World C} (hw : FindsAll w) (hframe : Frame w w') : FindsAll w' := by
  obtain ⟨⟨sim, log, bound, released, trees, openings, finds, signs, alternative, operatorLog⟩,
    signer, slog, cache⟩ := w'
  obtain ⟨rfl, -, rfl, rfl, -, rfl, rfl, -, -⟩ := hframe
  exact ⟨hw.opened, hw.finds⟩

theorem FindsAll.query (t : (unifSpec + HashSpec).Domain) :
    Triple (fun w : StagedRun.World C => Replay w ∧ FindsAll w)
      (liftM (liftM (StagedSpec.query (.inl t)) : OracleComp StagedSpec _) : RM C _) fun _ => FindsAll := by
  intro w hw z hz
  obtain ⟨c, -, h2⟩ := (mem_support_runW_query t w z).1 hz
  have hle := (runW_mono _ w z hz).1
  rw [h2] at hle ⊢
  exact hw.2.transport w.signer w.log c hle ⟨rfl, rfl, rfl, keptResolve_mono hw.1.keyCache hle, fun _ _ h => h⟩

theorem FindsAll.bind {w : StagedRun.World C} (hw : FindsAll w) (e : LeafIndex) (m : Message)
    (hm : ∀ m', w.r.bound e = some m' → m' = m) :
    FindsAll { w with r := { w.r with bound := Function.update w.r.bound e (some m) } } := by
  have hkeep : ∀ e' m', w.r.bound e' = some m' → Function.update w.r.bound e (some m) e' = some m' := by
    intro e' m' hb
    by_cases he : e' = e
    · subst he
      rw [Function.update_self, hm m' hb]
    · rw [Function.update_of_ne he]
      exact hb
  refine ⟨fun e' seed h => ?_, fun e' o h => ?_⟩
  · obtain ⟨m', hb, hsb⟩ := hw.opened e' seed h
    exact ⟨m', hkeep e' m' hb, hsb⟩
  · obtain ⟨m', hb, hsb, hs⟩ := hw.finds e' o h
    exact ⟨m', hkeep e' m' hb, hsb, hs⟩

theorem FindsAll.alternative {w : StagedRun.World C} (hw : FindsAll w) (a : Option (LeafIndex × Digest)) :
    FindsAll { w with r := { w.r with alternative := a } } :=
  ⟨hw.opened, hw.finds⟩

/-! ## The answers of the staged signer -/

/-- A successful `opening` binds the staged signer to its message. -/
theorem opening_binds {c : HashSpec.QueryCache} {st next : StateA} {e : LeafIndex} {m : Message}
    {answer : Option AnswerA} (h : Resolves c (answerA Unforgeability.H st (.opening e m)) (answer, next))
    (hsome : answer ≠ none) : next.bound e = some m := by
  simp only [answerA] at h
  split at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h.pure_inv.symm
    exact (hsome rfl).elim
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h.pure_inv.symm
    simp [StateA.bind]

/-- A `find` with the bound message is the whole result of the search. -/
theorem find_resolves {c : HashSpec.QueryCache} {st next : StateA} {e : LeafIndex} {m : Message}
    {answer : Option AnswerA} (h : Resolves c (answerA Unforgeability.H st (.find e m)) (answer, next))
    (hb : st.bound e = some m) :
    next = st ∧ ∃ o, Resolves c (search Unforgeability.H st e m) o ∧ answer = o.map fun r => .found r.1 r.2 := by
  simp only [answerA] at h
  split at h
  · rename_i hne
    exact (hne hb).elim
  · obtain ⟨found, hfound, h⟩ := h.of_bind
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h.pure_inv.symm
    exact ⟨rfl, found, hfound, rfl⟩

/-! ## The four requests -/

theorem findsAll_opening (e : LeafIndex) :
    Triple (fun w : StagedRun.World C => Replay w ∧ FindsAll w) (askOpening e : RM C _) fun _ => FindsAll := by
  intro w ⟨hr, hw⟩ z hz
  unfold askOpening at hz
  obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  rw [mem_support_runW_get] at hy
  subst hy
  dsimp only at hz
  split at hz <;> try (obtain rfl := eq_of_mem_support_runW_pure hz; exact hw)
  rename_i m _ hbound
  obtain ⟨⟨answer, w₁⟩, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  obtain ⟨signer, cache, hrun, hw₁⟩ := (mem_support_runW_requestA _ w _).1 hy
  dsimp only at hw₁ hrun hz
  subst hw₁
  obtain ⟨hle, hres, hk⟩ := signer_run hr.keyCache hrun
  have h₁ := hw.transport signer (w.log ++ [⟨.opening e m, answer⟩]) cache hle hk
  obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  rw [mem_support_runW_modify] at hy
  subst hy
  obtain rfl := eq_of_mem_support_runW_pure hz
  refine ⟨fun e' seed h => ?_, h₁.finds⟩
  by_cases he : e' = e
  · subst he
    simp only [Function.update_self, Option.some.injEq] at h
    exact ⟨m, hbound, opening_binds hres (by rintro rfl; cases h)⟩
  · simp only [Function.update_of_ne he] at h
    exact h₁.opened e' seed h

/-- `find` after a successful opening saves the whole result of the search. Round 2 of `R` gives
the successful saved opening (`askOpening_kept`), and the obligation `find` of `keeps_handler` has
it. -/
theorem findsAll_find (e : LeafIndex) :
    Triple (fun w : StagedRun.World C => Replay w ∧ FindsAll w ∧ ∃ seed, w.r.openings e = some (some seed))
      (askFind e : RM C _) fun _ => FindsAll := by
  rintro w ⟨hr, hw, seed, hseed⟩ z hz
  unfold askFind at hz
  obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  rw [mem_support_runW_get] at hy
  subst hy
  dsimp only at hz
  split at hz <;> try (obtain rfl := eq_of_mem_support_runW_pure hz; exact hw)
  rename_i m _ hbound
  obtain ⟨m', hb', hsb⟩ := hw.opened e seed hseed
  rw [hbound, Option.some.injEq] at hb'
  subst hb'
  obtain ⟨⟨answer, w₁⟩, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  obtain ⟨signer, cache, hrun, hw₁⟩ := (mem_support_runW_requestA _ w _).1 hy
  dsimp only at hw₁ hrun hz
  subst hw₁
  obtain ⟨hle, hres, hk⟩ := signer_run hr.keyCache hrun
  obtain ⟨rfl, o, hsearch, rfl⟩ := find_resolves hres hsb
  have h₁ := hw.transport w.signer (w.log ++ [⟨.find e m, o.map fun r => .found r.1 r.2⟩]) cache hle hk
  obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  rw [mem_support_runW_modify] at hy
  subst hy
  obtain rfl := eq_of_mem_support_runW_pure hz
  refine ⟨h₁.opened, fun e' o' h => ?_⟩
  by_cases he : e' = e
  · subst he
    simp only [Function.update_self, Option.some.injEq] at h
    obtain rfl : o' = o := by
      rw [← h]
      rcases o with _ | ⟨r, x⟩ <;> rfl
    exact ⟨m, hbound, hsb, hsearch⟩
  · simp only [Function.update_of_ne he] at h
    exact h₁.finds e' o' h

theorem findsAll_sign (e : LeafIndex) :
    Triple (fun w : StagedRun.World C => Replay w ∧ FindsAll w) (askSign e : RM C _) fun _ => FindsAll := by
  intro w ⟨hr, hw⟩ z hz
  unfold askSign at hz
  obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  rw [mem_support_runW_get] at hy
  subst hy
  dsimp only at hz
  split at hz <;> try (obtain rfl := eq_of_mem_support_runW_pure hz; exact hw)
  rename_i m _ _
  obtain ⟨⟨answer, w₁⟩, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  obtain ⟨signer, cache, hrun, hw₁⟩ := (mem_support_runW_requestA _ w _).1 hy
  dsimp only at hw₁ hrun hz
  subst hw₁
  obtain ⟨hle, -, hk⟩ := signer_run hr.keyCache hrun
  have h₁ := hw.transport signer (w.log ++ [⟨.sign e m, answer⟩]) cache hle hk
  obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  rw [mem_support_runW_modify] at hy
  subst hy
  obtain rfl := eq_of_mem_support_runW_pure hz
  exact ⟨h₁.opened, h₁.finds⟩

theorem findsAll_tree (pk : LeanXmssStaged.PublicKeyA) (b : Fin (2 ^ LAYER_HEIGHT)) :
    Triple (fun w : StagedRun.World C => Replay w ∧ FindsAll w) (treeR pk b : RM C _) fun _ => FindsAll := by
  intro w ⟨hr, hw⟩ z hz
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
  obtain ⟨hle, -, hk⟩ := signer_run hr.keyCache hrun
  have h₁ := hw.transport signer (w.log ++ [⟨.tree b, answer⟩]) cache hle hk
  have tail : ∀ (tree? : Option (Tsig.BottomTree × Digest)),
      z ∈ support (runW ((modify fun st => { st with trees := Function.update st.trees b (some tree?) }) >>=
        fun _ => (pure tree? : RM C _)) { w with signer, log := w.log ++ [⟨.tree b, answer⟩], cache }) →
      FindsAll z.2 := by
    intro tree? hz
    obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    rw [mem_support_runW_modify] at hy
    subst hy
    obtain rfl := eq_of_mem_support_runW_pure hz
    exact ⟨h₁.opened, h₁.finds⟩
  split at hz
  · obtain ⟨⟨pads, w₃⟩, hpads, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    have hw₃ := runW_probComp _ _ _ hpads
    dsimp only at hw₃ hz
    subst hw₃
    obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    obtain rfl := eq_of_mem_support_runW_pure hy
    exact tail _ hz
  · obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    obtain rfl := eq_of_mem_support_runW_pure hy
    exact tail none hz

end ThresholdLeanXmss.Reduction.ReplayFailed
