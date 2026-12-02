module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.ReplayCore

/-!
# The replay invariant of the staged run of `R A`

`Replay w` holds between two answers of `R`. The cache of the random oracle fixes each kept answer
of `R` as a computation of the staged signer.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.ReplayFacts

open OracleComp OracleSpec DeterministicSigning
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open LeanXmssStaged (IdealKey StateA AnswerA PublicKeyA RequestA answerA schemeA search)
open LeanXmssStaged.CappedChain (KeptResolve treeReply)
open ThresholdLeanXmss.Tprf ThresholdLeanXmss.Reduction.StagedRun

variable {C : Committee}

-- A hypothesis `z ∈ support prog` used as a term makes Lean unfold the whole program otherwise.
attribute [local irreducible] MonadAttach.support

/-- The replay facts of a world between two answers of `R`. -/
structure Replay (w : StagedRun.World C) : Prop where
  param : w.signer.secretKey.publicParam = w.signer.key.publicParam
  keyCache : KeptResolve w.cache w.signer.key w.signer.secretKey
  /-- Each kept tree answer of `R` is the reply of a fixed build, also a failed one. -/
  trees : ∀ b kept, w.r.trees b = some kept → ∃ t,
    Resolves w.cache (treeComputation w.signer.key w.signer.secretKey b.val) t ∧
      Resolves w.cache (treeReply w.signer.key b t) (kept.map savedAnswer)
  /-- Each successful `find` of `R` is the fixed search of the bound message. -/
  finds : FindReplay w
  /-- After a successful `find`, the kept `sign` is a signature with the randomizer of `find` and
  with the fixed chain values at its codeword. -/
  signs : ∀ e r d kept, w.r.finds e = some (some (r, d)) → w.r.signs e = some kept →
    ∃ σ, kept = some σ ∧ σ.bottom.randomizer = r ∧
      Resolves w.cache (chainVector w.signer.key e d) σ.bottom.chainValues
  /-- Each kept signature is the fixed result of `cold` at the bound message. -/
  saved : ∀ e σ, w.r.signs e = some (some σ) → ∃ m, w.r.bound e = some m ∧
    Resolves w.cache (cold w.signer.key w.signer.secretKey.publicParam w.signer.secretKey.top e m) (.ok σ)
  /-- A filled sign slot has a successful `find`. -/
  signFind : ∀ e, w.r.signs e ≠ none → ∃ found, w.r.finds e = some (some found)

/-- The log facts and the replay facts. -/
def ReplayInv (pk : PublicKeyA) (w : StagedRun.World C) : Prop := LogInv pk w ∧ Replay w

/-! ## One answer of the staged signer -/

/-- One answer of the staged signer keeps its key, `P`, its top tree and its bindings, and the cache
after it fixes its kept trees. -/
structure SignerKeeps (st next : StateA) (c : HashSpec.QueryCache) : Prop where
  key : next.key = st.key
  param : next.secretKey.publicParam = st.secretKey.publicParam
  top : next.secretKey.top = st.secretKey.top
  keyCache : KeptResolve c next.key next.secretKey
  bound : ∀ e m, st.bound e = some m → next.bound e = some m

/-- One answer of the staged signer in the random-oracle model is fixed by the cache after it,
and it keeps the signer. -/
theorem signer_run {st : StateA} {request : RequestA} {cache : HashSpec.QueryCache} {answer : Option AnswerA}
    {next : StateA} {cache' : HashSpec.QueryCache} (hkept : KeptResolve cache st.key st.secretKey)
    (h : ((answer, next), cache') ∈ support ((simulateQ HashSpec.romImpl (schemeA.sign st request)).run cache)) :
    cache ≤ cache' ∧ Resolves cache' (answerA Unforgeability.H st request) (answer, next) ∧
      SignerKeeps st next cache' := by
  obtain ⟨hle, hres, hmem⟩ := LeanXmssStaged.run_liftM_hash (answerA Unforgeability.H st request) cache ((answer, next), cache') h
  obtain ⟨hkey, hparam, htop, hkc⟩ :=
    LeanXmssStaged.CappedChain.KeyFamily.step ⟨rfl, rfl, rfl, keptResolve_mono hkept hle⟩ request answer next hres
  obtain ⟨-, hsb, -, -⟩ := signerStep st request answer next hmem
  refine ⟨hle, hres, hkey, hparam, htop, hkc, fun e m hb => ?_⟩
  rcases hsb with hsb | ⟨e', m', -, hr, hsb⟩
  · rw [hsb]
    exact hb
  · rw [hsb]
    by_cases he : e = e'
    · subst he
      simp only [StateA.refuses, hb, Option.any_some, bne_eq_false_iff_eq] at hr
      rw [Function.update_self, hr]
    · rw [Function.update_of_ne he]
      exact hb

/-! ## Changes of the world -/

/-- A step of the staged signer and a larger cache keep the replay facts. -/
theorem Replay.transport {w : StagedRun.World C} (hw : Replay w) (signer : StateA) (log : StagedLog)
    (cache : HashSpec.QueryCache) (hle : w.cache ≤ cache) (hk : SignerKeeps w.signer signer cache) :
    Replay { w with signer, log, cache } where
  param := by
    show signer.secretKey.publicParam = signer.key.publicParam
    rw [hk.param, hk.key]
    exact hw.param
  keyCache := hk.keyCache
  trees b kept h := by
    obtain ⟨t, ht, hreply⟩ := hw.trees b kept h
    refine ⟨t, ?_, ?_⟩
    · show Resolves cache (treeComputation signer.key signer.secretKey b.val) t
      rw [hk.key, treeComputation_congr _ _ hk.param hk.top]
      exact ht.mono hle
    · show Resolves cache (treeReply signer.key b t) _
      rw [hk.key]
      exact hreply.mono hle
  finds e found h := by
    obtain ⟨m, hb, hsb, hs⟩ := hw.finds e found h
    refine ⟨m, hb, hk.bound e m hsb, ?_⟩
    show Resolves cache (search Unforgeability.H signer e m) (some found)
    rw [search_congr hk.key]
    exact hs.mono hle
  signs e r d kept hf hs := by
    obtain ⟨σ, h₁, h₂, h₃⟩ := hw.signs e r d kept hf hs
    refine ⟨σ, h₁, h₂, ?_⟩
    show Resolves cache (chainVector signer.key e d) σ.bottom.chainValues
    rw [hk.key]
    exact h₃.mono hle
  saved e σ h := by
    obtain ⟨m, hb, hs⟩ := hw.saved e σ h
    refine ⟨m, hb, ?_⟩
    show Resolves cache (cold signer.key signer.secretKey.publicParam signer.secretKey.top e m) (.ok σ)
    rw [hk.key, hk.param, hk.top]
    exact hs.mono hle
  signFind := hw.signFind

/-- A change of the parts that `Frame` leaves free keeps the replay facts. -/
theorem Replay.frame {w w' : StagedRun.World C} (hw : Replay w) (hframe : Frame w w') : Replay w' := by
  obtain ⟨⟨sim, log, bound, released, trees, openings, finds, signs, alternative, operatorLog⟩,
    signer, slog, cache⟩ := w'
  obtain ⟨rfl, -, rfl, rfl, rfl, -, rfl, rfl, -⟩ := hframe
  exact ⟨hw.param, hw.keyCache, hw.trees, hw.finds, hw.signs, hw.saved, hw.signFind⟩

/-- A coin or a hash call keeps the replay facts. -/
theorem Replay.query (t : (unifSpec + HashSpec).Domain) :
    Triple (Replay (C := C)) (liftM (liftM (StagedSpec.query (.inl t)) : OracleComp StagedSpec _) : RM C _)
      fun _ => Replay := by
  intro w hw z hz
  obtain ⟨c, -, h2⟩ := (mem_support_runW_query t w z).1 hz
  have hle := (runW_mono _ w z hz).1
  rw [h2] at hle ⊢
  exact hw.transport w.signer w.log c hle ⟨rfl, rfl, rfl, keptResolve_mono hw.keyCache hle, fun _ _ h => h⟩

/-- The binding of round 1 keeps the replay facts. -/
theorem Replay.bind {w : StagedRun.World C} (hw : Replay w) (e : LeafIndex) (m : Message)
    (hm : ∀ m', w.r.bound e = some m' → m' = m) :
    Replay { w with r := { w.r with bound := Function.update w.r.bound e (some m) } } := by
  have hkeep : ∀ e' m', w.r.bound e' = some m' → Function.update w.r.bound e (some m) e' = some m' := by
    intro e' m' hb
    by_cases he : e' = e
    · subst he
      rw [Function.update_self, hm m' hb]
    · rw [Function.update_of_ne he]
      exact hb
  refine ⟨hw.param, hw.keyCache, hw.trees, fun e' found h => ?_, hw.signs, fun e' σ h => ?_, hw.signFind⟩
  · obtain ⟨m', hb, hsb, hs⟩ := hw.finds e' found h
    exact ⟨m', hkeep e' m' hb, hsb, hs⟩
  · obtain ⟨m', hb, hs⟩ := hw.saved e' σ h
    exact ⟨m', hkeep e' m' hb, hs⟩

/-- The saved alternative keeps the replay facts. -/
theorem Replay.alternative {w : StagedRun.World C} (hw : Replay w) (a : Option (LeafIndex × Digest)) :
    Replay { w with r := { w.r with alternative := a } } :=
  ⟨hw.param, hw.keyCache, hw.trees, hw.finds, hw.signs, hw.saved, hw.signFind⟩

/-! ## Facts on the answers of the staged signer -/

/-- The answer of `tree` that `R` keeps is the answer of the staged signer. -/
theorem savedAnswer_tree (data : LeanXmssStaged.TreeData)
    (pads : Fin (2 ^ LAYER_HEIGHT) × Fin V × Bool → BitVec 128) (commitments : Vector Digest (2 ^ LAYER_HEIGHT)) :
    savedAnswer (⟨Vector.ofFn fun k => Vector.ofFn fun i =>
        (Tsig.lanes2 (pads (k, i, false)), Tsig.lanes2 (pads (k, i, true)), data.chainEnds[k][i]),
      commitments, data.root, data.topSignature⟩, data.topSeed) = .tree data := by
  obtain ⟨ends, root, topSignature, topSeed⟩ := data
  simp only [savedAnswer, AnswerA.tree.injEq, LeanXmssStaged.TreeData.mk.injEq, and_true]
  refine Vector.ext fun k hk => Vector.ext fun i hi => ?_
  simp

/-- A tree reply is no answer or a tree answer. -/
theorem treeReply_answer {c : HashSpec.QueryCache} {key : IdealKey} {b : Fin (2 ^ LAYER_HEIGHT)} {t : CachedTree}
    {a : Option AnswerA} (h : Resolves c (treeReply key b t) a) :
    (a = none ∨ ∃ data, a = some (.tree data)) ∧ ((∃ data, a = some (.tree data)) → ∃ top, t.top = .ok top) := by
  unfold treeReply at h
  split at h
  · rw [← h.pure_inv]
    exact ⟨.inl rfl, fun ⟨_, h⟩ => by cases h⟩
  · rename_i top htop
    obtain ⟨ends, -, h⟩ := h.of_bind
    rw [← h.pure_inv]
    exact ⟨.inr ⟨_, rfl⟩, fun _ => ⟨top, htop⟩⟩

/-- A fixed `find` of the staged signer keeps its state, and a successful one is the fixed search of
the bound message. -/
theorem find_answer {c : HashSpec.QueryCache} {st next : StateA} {e : LeafIndex} {m : Message}
    {answer : Option AnswerA} (h : Resolves c (answerA Unforgeability.H st (.find e m)) (answer, next)) :
    next = st ∧ ∀ r x, answer = some (.found r x) →
      st.bound e = some m ∧ Resolves c (search Unforgeability.H st e m) (some (r, x)) := by
  simp only [answerA] at h
  split at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h.pure_inv.symm
    exact ⟨rfl, fun _ _ h => by cases h⟩
  · rename_i hb
    obtain ⟨found, hfound, h⟩ := h.of_bind
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h.pure_inv.symm
    refine ⟨rfl, fun r x hx => ⟨not_not.1 hb, ?_⟩⟩
    rcases found with _ | ⟨r', x'⟩
    · cases hx
    · simp only [Option.map_some, Option.some.injEq, AnswerA.found.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      exact hfound

/-! ## The start -/

/-- The replay invariant holds after key generation. -/
theorem replayInv_start (keys : PublicKeyA × StateA) (cache : HashSpec.QueryCache) (sim : SimulatorState C)
    (hkeys : (keys, cache) ∈ support ((simulateQ HashSpec.romImpl schemeA.keyGen).run ∅)) :
    ReplayInv keys.1 (⟨RState.init sim, keys.2, [], cache⟩ : StagedRun.World C) := by
  obtain ⟨key, ⟨-, hkey, -⟩, hbound, hcache, hparam⟩ := keyGen_facts (keys, cache) hkeys
  refine ⟨⟨fun _ h => (by cases h), fun _ h => (by cases h), by simp [LeanXmssStaged.AdmissibleA], fun _ h => (by cases h),
    fun e => Or.inl ?_, fun _ _ _ h => (by cases h)⟩, ⟨?_, fun t ht => ?_, fun _ _ h => (by cases h),
    fun _ _ h => (by cases h), fun _ _ _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ h => (h rfl).elim⟩⟩
  · dsimp only at hbound ⊢
    rw [hbound]
  · dsimp only at hparam hkey ⊢
    rw [hparam, hkey]
  · dsimp only at hcache ht
    rw [hcache] at ht
    cases ht

end ThresholdLeanXmss.Reduction.ReplayFacts
