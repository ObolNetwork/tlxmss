module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedInvariants
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SeedLaneMatchRun
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.ProgramFacts

/-!
# Each answer of `R` keeps an invariant

`keeps_handler` reduces "each answer of `R` keeps `I`" to the obligations in `Obligations`. They
are the four requests of `R`, the binding of round 1, the alternative opening of round 2, the coins
and the hash, and each change of a part that `Frame` leaves free.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.StagedRun

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec ofOutputLanes ofFnInOrder)
open LeanXmssStaged (RequestA AnswerA PublicKeyA StateA commitmentInput)
open ThresholdLeanXmss.Tprf

variable {C : Committee}

/-! ## More runs -/

theorem mem_support_runW_get (w : World C) (z : RState C × World C) :
    z ∈ support (runW (get : RM C (RState C)) w) ↔ z = (w.r, w) := by
  simp [runW, StateT.run_get]

theorem mem_support_runW_modify (g : RState C → RState C) (w : World C) (z : Unit × World C) :
    z ∈ support (runW (modify g : RM C Unit) w) ↔ z = ((), { w with r := g w.r }) := by
  simp [runW, StateT.run_modify]

theorem mem_support_runW_map {α β : Type} (f : α → β) (m : RM C α) (w : World C) (z : β × World C) :
    z ∈ support (runW (f <$> m) w) ↔ ∃ y ∈ support (runW m w), z = (f y.1, y.2) := by
  rw [map_eq_bind_pure_comp, mem_support_runW_bind]
  simp only [Function.comp_apply, mem_support_runW_pure]

theorem eq_of_mem_support_runW_pure {α : Type} {a : α} {w : World C} {z : α × World C}
    (hz : z ∈ support (runW (pure a : RM C α) w)) : z = (a, w) :=
  (mem_support_runW_pure a w z).1 hz

/-- The commitment of `R` is in the cache after its hash call. -/
theorem commitmentR_cached (publicParam : PublicParam) (e : LeafIndex) (seed : Digest) (w : World C)
    (z : Digest × World C) (hz : z ∈ support (runW (commitmentR publicParam e seed : RM C Digest) w)) :
    z.2 = { w with cache := z.2.cache } ∧
      ∃ o, z.2.cache (commitmentInput publicParam e seed) = some o ∧ z.1 = halfOf 0 (ofOutputLanes o) := by
  simp only [commitmentR, LeanXmssStaged.commitment, bind_assoc, pure_bind] at hz
  obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  obtain ⟨c, hc, hy2⟩ := (mem_support_runW_query (.inr _) w y).1 hy
  rw [mem_support_runW_pure] at hz
  subst hz
  rw [hy2]
  exact ⟨rfl, y.1, QueryImpl.withCaching_run_caches uniformSampleImpl _ w.cache (y.1, c) hc, rfl⟩

/-! ## The obligations -/

/-- Two worlds that agree on each part but the state of the simulator, the log of the threshold-PRF
experiment, the released operators and the log of the operators. -/
def Frame (w w' : World C) : Prop :=
  w'.signer = w.signer ∧ w'.log = w.log ∧ w'.cache = w.cache ∧ w'.r.bound = w.r.bound ∧
    w'.r.signs = w.r.signs ∧ w'.r.openings = w.r.openings ∧ w'.r.finds = w.r.finds ∧
    w'.r.trees = w.r.trees ∧ w'.r.alternative = w.r.alternative

/-- What an invariant `I` needs, so that each answer of `R` keeps it. -/
structure Obligations (pk : PublicKeyA) (I : World C → Prop) : Prop where
  frame : ∀ w w', I w → Frame w w' → I w'
  query : ∀ t, Triple I (liftM (liftM (StagedSpec.query (.inl t)) : OracleComp StagedSpec _) : RM C _)
    fun _ => I
  opening : ∀ e, Triple I (askOpening e : RM C _) fun _ => I
  find : ∀ e, Triple (fun w => I w ∧ ∃ seed, w.r.openings e = some (some seed)) (askFind e : RM C _)
    fun _ => I
  sign : ∀ e, Triple (fun w => I w ∧ (∃ found, w.r.finds e = some (some found)) ∧
    ∃ tree, w.r.trees (Tsig.treeOf e) = some (some tree)) (askSign e : RM C _) fun _ => I
  tree : ∀ b, Triple I (treeR pk b : RM C _) fun result w => I w ∧ ∀ tree seed, result = some (tree, seed) →
    tree.commitments = Vector.ofFn fun k => pk.commitments[(Tsig.bottomKey b k).toNat]?.getD ⟨0, 0⟩
  bind : ∀ w e m, I w → (∀ m', w.r.bound e = some m' → m' = m) →
    I { w with r := { w.r with bound := Function.update w.r.bound e (some m) } }
  alternative : ∀ w e combined seed, I w → w.r.openings e = some (some seed) → combined ≠ seed →
    (∃ o, w.cache (commitmentInput pk.publicKey.publicParam e combined) = some o ∧
      pk.commitments[e.toNat]? = some (halfOf 0 (ofOutputLanes o))) →
    I { w with r := { w.r with alternative := some (e, combined) } }

/-! ## The answers of `R` -/

theorem keeps_pure {I : World C → Prop} {α : Type} (a : α) : Triple I (pure a : RM C α) fun _ => I :=
  Triple.pure (post := fun _ => I) a

theorem keeps_pure_and {I P : World C → Prop} {α : Type} (a : α) :
    Triple (fun w => I w ∧ P w) (pure a : RM C α) fun _ => I :=
  (keeps_pure a).mono (fun _ h => h.1) fun _ _ h => h

section Steps

variable {pk : PublicKeyA} {I : World C → Prop} (hob : Obligations pk I)
include hob

theorem keeps_frame (g : RState C → RState C) (hg : ∀ w, Frame w { w with r := g w.r }) :
    Triple I (modify g : RM C Unit) fun _ => I :=
  (Triple.modify (post := fun _ => I) g).mono (fun w hw => hob.frame w _ hw (hg w)) fun _ _ h => h

theorem keeps_readF (x : Tsig.Point) : Triple I (readF x : RM C Digest) fun _ => I := by
  unfold readF
  split
  · exact Triple.bind (hob.opening _) fun _ => keeps_pure _
  · refine Triple.get_bind fun st => ?_
    split
    · rename_i hfind htree
      split
      · refine Triple.bind ((hob.sign _).mono (fun w h => ⟨h.1, ⟨_, h.2 ▸ hfind⟩, ⟨_, h.2 ▸ htree⟩⟩)
          fun _ _ h => h) fun s => ?_
        split <;> exact keeps_pure _
      · exact keeps_pure_and _
    · exact keeps_pure_and _
  · exact keeps_pure _

theorem keeps_simulatorOracle (log : Log C) (t : SimulatorSpec.Domain) :
    Triple I (simulatorOracle log t : RM C _) fun _ => I := by
  rcases t with n | x
  · exact hob.query (.inl n)
  · simp only [simulatorOracle]
    split
    · intro w hw z hz
      obtain ⟨y, hy, rfl⟩ := (mem_support_runW_map _ _ _ _).1 hz
      exact keeps_readF hob x w hw y hy
    · exact keeps_pure _

theorem keeps_runSim {α : Type} (log : Log C) (step : StateT (SimulatorState C) (OracleComp SimulatorSpec) α) :
    Triple I (runSim log step : RM C α) fun _ => I := by
  unfold runSim
  refine Triple.get_bind fun st => ?_
  refine Triple.bind ((Triple.simulateQ _ _ (keeps_simulatorOracle hob log) _).mono (fun _ h => h.1)
    fun _ _ h => h) fun x => Triple.bind (keeps_frame hob _ fun w => ?_) fun _ =>
      keeps_pure _
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem keeps_evalR (i : C.Party) (J : C.Quorum) (x : Tsig.Point) (ec : Message) :
    Triple I (evalR i J x ec : RM C _) fun _ => I := by
  unfold evalR
  refine Triple.get_bind fun st => ?_
  split
  · exact keeps_pure_and _
  · intro w hw z hz
    obtain ⟨y, hy, rfl⟩ := (mem_support_runW_map _ _ _ _).1 hz
    exact keeps_runSim hob _ _ w hw.1 y hy

theorem keeps_commitmentR (publicParam : PublicParam) (e : LeafIndex) (seed : Digest) :
    Triple I (commitmentR publicParam e seed : RM C Digest) fun _ => I := by
  simp only [commitmentR, LeanXmssStaged.commitment, bind_assoc, pure_bind]
  exact Triple.bind (hob.query _) fun _ => keeps_pure _

omit hob in
/-- `askOpening` keeps the seed that it gives. -/
theorem askOpening_kept (e : LeafIndex) (w : World C) (z : Option Digest × World C)
    (hz : z ∈ support (runW (askOpening e : RM C _) w)) :
    ∀ seed, z.1 = some seed → z.2.r.openings e = some (some seed) := by
  unfold askOpening at hz
  obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  rw [mem_support_runW_get] at hy
  subst hy
  dsimp only at hz
  split at hz
  · rename_i seed' hopen
    rw [mem_support_runW_pure] at hz
    subst hz
    intro seed hseed
    simp only at hseed
    rw [hopen, hseed]
  · rw [mem_support_runW_pure] at hz
    subst hz
    intro seed hseed
    cases hseed
  · obtain ⟨y, -, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    obtain ⟨y', hy', hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    rw [mem_support_runW_modify] at hy'
    subst hy'
    rw [mem_support_runW_pure] at hz
    subst hz
    intro seed hseed
    simp only at hseed
    simp only [Function.update_self, hseed]

theorem keeps_round1 (i : C.Party) (J : C.Quorum) (e : LeafIndex) (m : Message) :
    Triple I (answerR pk (.round1 i J e m) : RM C (Option Digest)) fun _ => I := by
  intro w hw z hz
  simp only [answerR] at hz
  obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  rw [mem_support_runW_get] at hy
  subst hy
  dsimp only at hz
  by_cases hguard : i ∈ w.r.log.corrupt ∨ i ∉ J.1 ∨ (w.r.bound e).any (· ≠ m) = true
  · simp only [hguard, ↓reduceIte] at hz
    obtain rfl := eq_of_mem_support_runW_pure (α := Option Digest) hz
    exact hw
  simp only [hguard, ↓reduceIte] at hz
  obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  rw [mem_support_runW_modify] at hy
  subst hy
  have hw₁ := hob.bind w e m hw fun m' hm' => by
    by_contra hne
    exact hguard (.inr (.inr (by simp [hm', hne])))
  obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  exact keeps_evalR hob _ _ _ _ y.2 (hob.opening e _ hw₁ y hy) z hz

theorem keeps_round2 (i : C.Party) (J : C.Quorum) (e : LeafIndex) (m : Message) (parts : C.Party → Digest) :
    Triple I (answerR pk (.round2 i J e m parts) : RM C (Option (Vector (Option Digest) V))) fun _ => I := by
  intro w hw z hz
  simp only [answerR] at hz
  obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  rw [mem_support_runW_get] at hy
  subst hy
  dsimp only at hz
  split at hz
  · obtain rfl := eq_of_mem_support_runW_pure hz
    exact hw
  obtain ⟨⟨tree?, w₁⟩, hy₁, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  obtain ⟨hw₁, htc⟩ := hob.tree _ w hw _ hy₁
  rcases tree? with _ | ⟨tree, s⟩
  · simp only at hz
    obtain rfl := eq_of_mem_support_runW_pure hz
    exact hw₁
  dsimp only at hz htc
  obtain ⟨⟨own?, w₂⟩, hy₂, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  have hw₂ := keeps_evalR hob _ _ _ _ w₁ hw₁ _ hy₂
  rcases own? with _ | own
  · simp only at hz
    obtain rfl := eq_of_mem_support_runW_pure hz
    exact hw₂
  dsimp only at hz
  obtain ⟨⟨c, w₃⟩, hy₃, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  have hw₃ := keeps_commitmentR hob _ _ _ w₂ hw₂ _ hy₃
  obtain ⟨-, o, ho, hc⟩ := commitmentR_cached _ _ _ w₂ _ hy₃
  dsimp only at hz hw₃ ho hc
  split at hz
  · obtain rfl := eq_of_mem_support_runW_pure hz
    exact hw₃
  rename_i hcommit
  obtain ⟨⟨seed?, w₄⟩, hy₄, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  have hw₄ := hob.opening _ w₃ hw₃ _ hy₄
  have hkept := askOpening_kept e w₃ _ hy₄
  have ho₄ : w₄.cache (commitmentInput pk.publicKey.publicParam e
      (Tsig.combine J (Function.update parts i own))) = some o := (runW_mono _ _ _ hy₄).1 ho
  rcases seed? with _ | seed
  · simp only at hz
    obtain rfl := eq_of_mem_support_runW_pure hz
    exact hw₄
  dsimp only at hz hw₄ hkept
  split at hz
  · rename_i hne
    obtain ⟨y₅, hy₅, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    rw [mem_support_runW_modify] at hy₅
    subst hy₅
    obtain rfl := eq_of_mem_support_runW_pure hz
    refine hob.alternative w₄ e _ seed hw₄ (hkept seed rfl) hne ⟨o, ho₄, ?_⟩
    have hc' : c = pk.commitments[e.toNat]?.getD ⟨0, 0⟩ := by
      rw [← commitments_keyOf pk e, ← htc tree s rfl]
      exact not_not.1 hcommit
    rw [Vector.getElem?_eq_getElem e.toNat_lt_size] at hc' ⊢
    rw [← hc, hc']
    rfl
  · obtain ⟨⟨found?, w₅⟩, hy₅, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    have hw₅ := hob.find _ w₄ ⟨hw₄, seed, hkept seed rfl⟩ _ hy₅
    rcases found? with _ | ⟨randomizer, codeword⟩
    · simp only at hz
      obtain rfl := eq_of_mem_support_runW_pure hz
      exact hw₅
    dsimp only at hz
    obtain ⟨y₆, hy₆, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    have hw₆ := keeps_frame hob _ (fun w => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) w₅ hw₅ y₆ hy₆
    obtain ⟨y₇, hy₇, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    have hw₇ := Triple.ofFnInOrder _ _ (fun l => by
      split
      · exact keeps_evalR hob _ _ _ _
      · exact keeps_pure _) y₆.2 hw₆ y₇ hy₇
    obtain rfl := eq_of_mem_support_runW_pure hz
    exact hw₇

theorem keeps_answerR (request : Tsig.Request C) : Triple I (answerR pk request : RM C _) fun _ => I := by
  cases request with
  | corrupt i =>
      simp only [answerR]
      refine Triple.get_bind fun st => ?_
      split
      · exact keeps_pure_and _
      · exact Triple.bind ((keeps_runSim hob _ _).mono (fun _ h => h.1) fun _ _ h => h) fun _ => keeps_pure _
  | tree b => exact (hob.tree b).mono (fun _ h => h) fun _ _ h => h.1
  | round1 i J e m => exact keeps_round1 hob i J e m
  | round2 i J e m parts => exact keeps_round2 hob i J e m parts

/-- Each answer of `R` keeps an invariant with the obligations. -/
theorem keeps_handler (t : (unifSpec + HashSpec + Tsig.OperatorSpec C).Domain) :
    Triple I ((ownR (C := C) + operatorR (C := C) pk) t) fun _ => I := by
  rcases t with (n | input) | request
  · exact hob.query (.inl n)
  · simp only [QueryImpl.add_apply_inl, ownR]
    split
    · exact Triple.get_bind fun st => (keeps_runSim hob _ _).mono (fun _ h => h.1) fun _ _ h => h
    · exact hob.query (.inr input)
  · simp only [QueryImpl.add_apply_inr]
    intro w hw z hz
    unfold operatorR at hz
    obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    rw [mem_support_runW_get] at hy
    subst hy
    dsimp only at hz
    have tail : ∀ (w' : World C) answer (z : (Tsig.OperatorSpec C).Range request × World C), I w' →
        z ∈ support (runW ((modify fun st => { st with operatorLog := st.operatorLog ++ [⟨request, answer⟩] }) >>=
          fun _ => (pure answer : RM C _)) w') → I z.2 := by
      intro w' answer z hw' hz
      obtain ⟨y₂, hy₂, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
      rw [mem_support_runW_modify] at hy₂
      subst hy₂
      obtain rfl := eq_of_mem_support_runW_pure hz
      exact hob.frame _ _ hw' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    split at hz
    · obtain ⟨y₁, hy₁, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
      obtain rfl := eq_of_mem_support_runW_pure hy₁
      exact tail w _ z hw hz
    · obtain ⟨y₁, hy₁, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
      exact tail y₁.2 _ z (keeps_answerR hob request w hw y₁ hy₁) hz

end Steps

end ThresholdLeanXmss.Reduction.StagedRun
