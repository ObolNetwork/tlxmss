module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedInvariantsLog

/-!
# The alternative opening of the staged run of `R A`

`AltInv` holds on each world between two answers of `R`. It gives `alternativeWins`.

- Each seed of an `.opening` answer, and each kept seed of `opening`, is the seed of the ideal key.
- A saved alternative is another seed, and the cache has its commitment input with the commitment of
  `pk` at its leaf index.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.StagedRun

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec ofOutputLanes)
open LeanXmssStaged (RequestA AnswerA PublicKeyA StateA IdealKey schemeA answerA
  commitmentInput KeyGenFacts AdmissibleA)
open ThresholdLeanXmss.Tprf

variable {C : Committee}

attribute [local irreducible] MonadAttach.support

/-- The facts of the alternative opening on a world, for the ideal key of the run. -/
structure AltInv (key : IdealKey) (pk : PublicKeyA) (w : World C) : Prop where
  signerKey : w.signer.key = key
  log : ∀ entry ∈ w.log, ∀ e seed, entry.2 = some (.opening e seed) → seed = key.seed .bottom e
  openings : ∀ e seed, w.r.openings e = some (some seed) → seed = key.seed .bottom e
  alternative : ∀ e seed, w.r.alternative = some (e, seed) → seed ≠ key.seed .bottom e ∧
    ∃ o, w.cache (commitmentInput pk.publicKey.publicParam e seed) = some o ∧
      pk.commitments[e.toNat]? = some (halfOf 0 (ofOutputLanes o))

/-- A world with the same key, kept seeds and alternative, a longer cache and a log with the seed
facts. -/
theorem AltInv.of_le {key : IdealKey} {pk : PublicKeyA} {w w' : World C} (hw : AltInv key pk w)
    (hkey : w'.signer.key = key)
    (hlog : ∀ entry ∈ w'.log, ∀ e seed, entry.2 = some (.opening e seed) → seed = key.seed .bottom e)
    (hopen : w'.r.openings = w.r.openings) (halt : w'.r.alternative = w.r.alternative)
    (hcache : w.cache ≤ w'.cache) : AltInv key pk w' := by
  refine ⟨hkey, hlog, ?_, ?_⟩
  · rw [hopen]
    exact hw.openings
  · intro e seed h
    rw [halt] at h
    obtain ⟨hne, o, ho, hc⟩ := hw.alternative e seed h
    exact ⟨hne, o, hcache ho, hc⟩

/-- The log after one answer of the staged signer keeps the seed facts. -/
theorem altLog_append {key : IdealKey} {w : World C} (hw : ∀ entry ∈ w.log, ∀ e seed,
      entry.2 = some (.opening e seed) → seed = key.seed .bottom e) (hkey : w.signer.key = key)
    (request : RequestA) (answer : Option AnswerA) (signer : StateA)
    (hstep : SignerStep w.signer request answer signer) :
    ∀ entry ∈ w.log ++ [⟨request, answer⟩], ∀ e seed,
      entry.2 = some (.opening e seed) → seed = key.seed .bottom e := by
  intro entry hentry e seed h
  rcases List.mem_append.1 hentry with hold | hnew
  · exact hw entry hold e seed h
  · rw [List.mem_singleton] at hnew
    subst hnew
    rw [← hkey]
    exact (hstep.2.2.2 e seed h).1

/-- A request of `R` that keeps the kept seeds and the alternative keeps `AltInv`. -/
theorem altInv_request {key : IdealKey} {pk : PublicKeyA} {w : World C} (hw : AltInv key pk w)
    (request : RequestA) (answer : Option AnswerA) (signer : StateA) (cache : HashSpec.QueryCache)
    (hrun : ((answer, signer), cache) ∈
      support ((simulateQ HashSpec.romImpl (schemeA.sign w.signer request)).run w.cache))
    (r : RState C) (hopen : r.openings = w.r.openings) (halt : r.alternative = w.r.alternative) :
    AltInv key pk (⟨r, signer, w.log ++ [⟨request, answer⟩], cache⟩ : World C) := by
  obtain ⟨hle, hmem⟩ := sign_facts _ _ _ _ _ _ hrun
  have hstep := signerStep _ _ _ _ hmem
  exact hw.of_le (hstep.1.trans hw.signerKey) (altLog_append hw.log hw.signerKey request answer signer hstep) hopen halt hle

theorem altInv_opening (key : IdealKey) (pk : PublicKeyA) (e : LeafIndex) :
    Triple (AltInv key pk) (askOpening e : RM C _) fun _ => AltInv key pk := by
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
    obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    rw [mem_support_runW_modify] at hy
    subst hy
    obtain rfl := eq_of_mem_support_runW_pure hz
    obtain ⟨hle, hmem⟩ := sign_facts _ _ _ _ _ _ hrun
    have hstep := signerStep _ _ _ _ hmem
    refine ⟨hstep.1.trans hw.signerKey, altLog_append hw.log hw.signerKey _ answer signer hstep, fun e' seed h => ?_,
      fun e' seed h => ?_⟩
    · by_cases he : e' = e
      · subst he
        simp only [Function.update_self, Option.some.injEq] at h
        rcases answer with _ | ⟨_ | ⟨e'', seed'⟩ | _ | _⟩
        · simp at h
        · simp at h
        · simp only [Option.some.injEq] at h
          subst h
          obtain ⟨hseed, m', hreq⟩ := hstep.2.2.2 e'' seed' rfl
          cases hreq
          rw [hseed, hw.signerKey]
        · simp at h
        · simp at h
      · simp only [Function.update_of_ne he] at h
        exact hw.openings e' seed h
    · obtain ⟨hne, o, ho, hc⟩ := hw.alternative e' seed h
      exact ⟨hne, o, hle ho, hc⟩

/-- `askFind`, `askSign` and `treeR` keep the kept seeds and the alternative. -/
theorem altInv_find (key : IdealKey) (pk : PublicKeyA) (e : LeafIndex) :
    Triple (AltInv key pk) (askFind e : RM C _) fun _ => AltInv key pk := by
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
  · obtain ⟨⟨answer, w₁⟩, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    obtain ⟨signer, cache, hrun, hw₁⟩ := (mem_support_runW_requestA _ w _).1 hy
    dsimp only at hw₁ hrun hz
    subst hw₁
    obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    rw [mem_support_runW_modify] at hy
    subst hy
    obtain rfl := eq_of_mem_support_runW_pure hz
    exact altInv_request hw _ answer signer cache hrun _ rfl rfl

theorem altInv_sign (key : IdealKey) (pk : PublicKeyA) (e : LeafIndex) :
    Triple (AltInv key pk) (askSign e : RM C _) fun _ => AltInv key pk := by
  intro w hw z hz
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
  · obtain ⟨⟨answer, w₁⟩, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    obtain ⟨signer, cache, hrun, hw₁⟩ := (mem_support_runW_requestA _ w _).1 hy
    dsimp only at hw₁ hrun hz
    subst hw₁
    obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    rw [mem_support_runW_modify] at hy
    subst hy
    obtain rfl := eq_of_mem_support_runW_pure hz
    exact altInv_request hw _ answer signer cache hrun _ rfl rfl

theorem altInv_tree (key : IdealKey) (pk : PublicKeyA) (b : Fin (2 ^ LAYER_HEIGHT)) :
    Triple (AltInv key pk) (treeR pk b : RM C _) fun _ => AltInv key pk := by
  intro w hw z hz
  unfold treeR at hz
  obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  rw [mem_support_runW_get] at hy
  subst hy
  dsimp only at hz
  split at hz
  · obtain rfl := eq_of_mem_support_runW_pure hz
    exact hw
  · obtain ⟨⟨answer, w₁⟩, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    obtain ⟨signer, cache, hrun, hw₁⟩ := (mem_support_runW_requestA _ w _).1 hy
    dsimp only at hw₁ hrun hz
    subst hw₁
    have tail : ∀ (tree? : Option (Tsig.BottomTree × Digest)),
        z ∈ support (runW ((modify fun st => { st with trees := Function.update st.trees b (some tree?) }) >>=
          fun _ => (pure tree? : RM C _)) { w with signer, log := w.log ++ [⟨.tree b, answer⟩], cache }) →
        AltInv key pk z.2 := by
      intro tree? hz
      obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
      rw [mem_support_runW_modify] at hy
      subst hy
      obtain rfl := eq_of_mem_support_runW_pure hz
      exact altInv_request hw _ answer signer cache hrun _ rfl rfl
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

/-- The log invariant and `AltInv` together meet the obligations. -/
theorem altObligations (key : IdealKey) (pk : PublicKeyA) :
    Obligations (C := C) pk fun w => LogInv pk w ∧ AltInv key pk w where
  frame w w' hw hframe := by
    refine ⟨(logObligations pk).frame w w' hw.1 hframe, ?_⟩
    obtain ⟨hs, hl, hc, -, -, ho, -, -, ha⟩ := hframe
    exact hw.2.of_le (by rw [hs]; exact hw.2.signerKey) (by rw [hl]; exact hw.2.log) ho ha (by rw [hc])
  query t w hw z hz := by
    refine ⟨(logObligations pk).query t w hw.1 z hz, ?_⟩
    have hle := (runW_mono _ w z hz).1
    obtain ⟨c, -, h2⟩ := (mem_support_runW_query t w z).1 hz
    rw [h2] at hle ⊢
    exact hw.2.of_le hw.2.signerKey hw.2.log rfl rfl hle
  opening e w hw z hz := ⟨logInv_opening pk e w hw.1 z hz, altInv_opening key pk e w hw.2 z hz⟩
  find e w hw z hz := ⟨logInv_find pk e w hw.1.1 z hz, altInv_find key pk e w hw.1.2 z hz⟩
  sign e w hw z hz := ⟨logInv_sign pk e w hw.1.1 z hz, altInv_sign key pk e w hw.1.2 z hz⟩
  tree b w hw z hz := by
    obtain ⟨h₁, h₂⟩ := logInv_tree pk b w hw.1 z hz
    exact ⟨⟨h₁, altInv_tree key pk b w hw.2 z hz⟩, h₂⟩
  bind w e m hw hm := ⟨(logObligations pk).bind w e m hw.1 hm, hw.2.of_le hw.2.signerKey hw.2.log rfl rfl le_rfl⟩
  alternative w e combined seed hw hopen hne hcache := by
    refine ⟨(logObligations pk).alternative w e combined seed hw.1 hopen hne hcache,
      hw.2.signerKey, hw.2.log, hw.2.openings, fun e' seed' h => ?_⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [← hw.2.openings e seed hopen]
    exact ⟨hne, hcache⟩

/-- The alternative facts hold at the end of each reachable run. -/
theorem altInv_reachable (A : Tsig.Adversary HashSpec C) (trace : StagedTrace C) (h : Reachable A trace) :
    ∃ w, (∃ key, AltInv key trace.publicKey w) ∧ trace.state = w.r ∧ trace.stagedLog = w.log ∧
      ∃ cache, (trace.verified, cache) ∈ support ((simulateQ HashSpec.romImpl
        (schemeA.verify trace.publicKey trace.output.message trace.output.signature)).run w.cache) := by
  obtain ⟨w, ⟨key, -, hw⟩, hstate, hlog, cache, hverify, -⟩ := reachable_induction A
    (fun pk w => ∃ key, LogInv pk w ∧ AltInv key pk w)
    (fun keys cache sim hkeys => by
      obtain ⟨key, hfacts, hbound, -, -⟩ := keyGen_facts (keys, cache) hkeys
      refine ⟨key, ⟨fun _ h => (by cases h), fun _ h => (by cases h), by simp [AdmissibleA],
        fun _ h => (by cases h), fun e => Or.inl ?_, fun _ _ _ h => (by cases h)⟩,
        hfacts.2.1, fun _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
      dsimp only at hbound ⊢
      rw [hbound])
    (fun pk t w ⟨key, hw⟩ z hz => ⟨key, keeps_handler (altObligations key pk) t w hw z hz⟩) trace h
  exact ⟨w, ⟨key, hw⟩, hstate, hlog, cache, hverify⟩

/-- An opening verifies when the cache has its commitment input with the commitment of `pk`. -/
theorem verify_opening (pk : PublicKeyA) (e : LeafIndex) (seed : Digest) (cache : HashSpec.QueryCache)
    (o : HashSpec.Range (commitmentInput pk.publicKey.publicParam e seed))
    (ho : cache (commitmentInput pk.publicKey.publicParam e seed) = some o)
    (hc : pk.commitments[e.toNat]? = some (halfOf 0 (ofOutputLanes o))) (verified : Bool)
    (cache' : HashSpec.QueryCache)
    (h : (verified, cache') ∈ support ((simulateQ HashSpec.romImpl
      (schemeA.verify pk ⟨0, 0, 0, 0⟩ (.opening e seed))).run cache)) : verified = true := by
  have h' : (verified, cache') ∈ support ((simulateQ XmssSecurity.HashSpec.randomOracle
      (LeanXmssStaged.verifyA Unforgeability.H pk ⟨0, 0, 0, 0⟩ (.opening e seed))).run cache) := by
    rw [← LeanXmssStaged.run_romImpl_liftM]
    exact h
  simp only [LeanXmssStaged.verifyA, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, mem_support_pure_iff] at h'
  obtain ⟨⟨c, c₁⟩, hc', h'⟩ := h'
  obtain ⟨o', ho', hcv⟩ := LeanXmssStaged.mem_support_commitment _ _ _ cache _ hc'
  have hle := LeanXmssStaged.le_of_mem_support_randomOracle _ hc'
  rw [hle ho, Option.some.injEq] at ho'
  subst ho'
  simp only [Prod.mk.injEq] at h'
  rw [h'.1]
  simp only at hcv
  simp [hc, hcv]

/-- `AlternativeWins`. -/
theorem alternativeWins : AlternativeWins C := by
  intro A trace h halt
  obtain ⟨w, ⟨key, hw⟩, hstate, hlog, cache, hverify⟩ := altInv_reachable A trace h
  obtain ⟨⟨e, seed⟩, hsome⟩ := Option.isSome_iff_exists.1 halt
  have hout : trace.output = ⟨⟨0, 0, 0, 0⟩, .opening e seed⟩ := by
    simp only [StagedTrace.output, outputR, hsome]
  rw [hstate] at hsome
  obtain ⟨hne, o, ho, hc⟩ := hw.alternative e seed hsome
  rw [hout] at hverify ⊢
  refine ⟨verify_opening _ e seed w.cache o ho hc _ cache hverify, ?_⟩
  rintro ⟨entry, hentry, -, hanswer⟩
  rw [hlog] at hentry
  exact hne (hw.log entry hentry e seed hanswer)

end ThresholdLeanXmss.Reduction.StagedRun
