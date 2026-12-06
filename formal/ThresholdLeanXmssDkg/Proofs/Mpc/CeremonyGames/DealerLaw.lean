module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.DeliveryEmulation
public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.DealerClear

/-!
# The emulated session of a family has the law of the dealer

With a fixed hash, the clear evaluation of a static program on two lists of seeds opens in each
batch the values on each list.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.Hash.Keccak (lanesBytes)
open OracleComp OracleSpec

variable {C : Committee} {ι : Type} {hs : OracleSpec ι} {P : Type}

/-! ## The clear evaluation with a fixed hash -/

section Fixed

variable (hash : Tsig.Hash C Id)

/-- A public step with a fixed hash has one value. -/
private theorem simulateQ_publicImpl_pureHash {α : Type} (oa : OracleComp PublicSpec α) :
    simulateQ (publicImpl (pureHash (hs := hs) hash)) oa =
      pure (evalAt (fun x => (hash.lanes x).run) oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => rw [simulateQ_pure, evalAt_pure]
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, evalAt_query_bind]
    simp only [publicImpl, TreeGeneration.pureHash, pure_bind]
    exact ih _

/-- One step of the clear evaluation with a fixed hash has one value. -/
private theorem clearStep_pureHash (seeds : C.Term → Seed) (second : Option (C.Term → Seed))
    (s : ClearState P) (i : Instr P) :
    ∃ t, Instr.clearStep (pureHash (hs := hs) hash) seeds second s i = pure t := by
  unfold Instr.clearStep
  split_ifs
  · exact ⟨s, rfl⟩
  · have one : ∃ r, i.clear (pureHash (hs := hs) hash) seeds second s = pure r := by
      cases i with
      | input block select => exact ⟨_, clear_input_two (hs := hs) hash seeds second s block select⟩
      | «public» step =>
        exact ⟨_, by simp only [Instr.clear, simulateQ_publicImpl_pureHash, pure_bind]; rfl⟩
      | _ => exact ⟨_, rfl⟩
    obtain ⟨r, hr⟩ := one
    rw [hr, pure_bind]
    cases r with
    | none => exact ⟨_, rfl⟩
    | some s' => exact ⟨s', rfl⟩

/-- The clear evaluation with a fixed hash has one value. -/
private theorem clearFrom_pureHash (seeds : C.Term → Seed) (second : Option (C.Term → Seed)) :
    ∀ (p : Program P) (s : ClearState P),
      ∃ t, p.clearFrom (pureHash (hs := hs) hash) seeds second s = pure t
  | [], s => ⟨s, rfl⟩
  | i :: p, s => by
    obtain ⟨t, ht⟩ := clearStep_pureHash (hs := hs) hash seeds second s i
    obtain ⟨t', ht'⟩ := clearFrom_pureHash seeds second p t
    refine ⟨t', ?_⟩
    unfold Program.clearFrom at ht' ⊢
    rw [List.foldlM_cons, ht, pure_bind, ht']

end Fixed

private theorem clearFrom_cons (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) (seeds : C.Term → Seed)
    (second : Option (C.Term → Seed)) (i : Instr P) (p : Program P) (s : ClearState P) :
    Program.clearFrom hash seeds second (i :: p) s =
      Instr.clearStep hash seeds second s i >>= fun t => p.clearFrom hash seeds second t :=
  List.foldlM_cons

/-- After an abort, the clear evaluation keeps its state. -/
private theorem clearFrom_of_failed (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) (seeds : C.Term → Seed)
    (second : Option (C.Term → Seed)) :
    ∀ (p : Program P) (s : ClearState P), s.failed = true → p.clearFrom hash seeds second s = pure s
  | [], _, _ => rfl
  | i :: p, s, hf => by
    have step : Instr.clearStep hash seeds second s i = pure s := by
      unfold Instr.clearStep
      simp only [hf, ↓reduceIte]
    unfold Program.clearFrom at *
    rw [List.foldlM_cons, step, pure_bind]
    exact clearFrom_of_failed hash seeds second p s hf

/-! ## The clear evaluation on two lists of seeds -/

section Two

variable (hash : Tsig.Hash C Id) (dealer seeds : C.Term → Seed)

/-- The state `s` on the seeds `dealer` with the second seeds `seeds` has the values of the state
`a` on `dealer` alone and the values of the state `b` on `seeds` alone. -/
private structure TwoStates (s a b : ClearState P) : Prop where
  wires : s.wires = a.wires
  circuits : s.circuits = a.circuits
  layer : s.layer = a.layer
  pending : s.pending.1 = a.pending.1
  pub : s.pub = a.pub
  openings : s.openings.map (·.1) = a.openings.map (·.1)
  failed : s.failed = a.failed
  shadow : s.shadow = b.wires
  shadowCircuits : s.circuits = b.circuits
  shadowLayer : s.layer = b.layer
  shadowPending : s.pending.2 = b.pending.1
  shadowOpenings : s.openings.map (·.2) = b.openings.map (·.1)

private theorem twoStates_step {i : Instr P}
    (hi : ∀ block select, i = Instr.input block select → block.static = true)
    {s a b t ta tb : ClearState P} (h : TwoStates s a b)
    (ht : Instr.clearStep (pureHash (hs := hs) hash) dealer (some seeds) s i = pure t)
    (hta : Instr.clearStep (pureHash (hs := hs) hash) dealer none a i = pure ta)
    (htb : Instr.clearStep (pureHash (hs := hs) hash) seeds none b i = pure tb)
    (fa : ta.failed = false) (fb : tb.failed = false) : TwoStates t ta tb := by
  have na : a.failed = false := by
    cases ha : a.failed
    · rfl
    · unfold Instr.clearStep at hta
      simp only [ha, ↓reduceIte] at hta
      rw [← (pure_inj _ _).1 hta, ha] at fa
      exact fa
  have nb : b.failed = false := by
    cases hb : b.failed
    · rfl
    · unfold Instr.clearStep at htb
      simp only [hb, ↓reduceIte] at htb
      rw [← (pure_inj _ _).1 htb, hb] at fb
      exact fb
  have ns : s.failed = false := h.failed.trans na
  unfold Instr.clearStep at ht hta htb
  simp only [ns, na, nb, Bool.false_eq_true, ↓reduceIte] at ht hta htb
  obtain ⟨hw, hc, hl, hp, hpub, ho, hf, hsh, hsc, hsl, hsp, hso⟩ := h
  cases i with
  | input block select =>
    rw [clear_input_two] at ht hta htb
    simp only [pure_bind, pure_inj] at ht hta htb
    subst ht hta htb
    have hst : block.static = true := hi block select rfl
    exact ⟨by simp [hw], by simp [hc, circuit_of_static hst (select s.pub),
      circuit_of_static hst (select a.pub)], hl, hp, hpub, ho, hf, by simp [hsh, shadowBits],
      by simp [hsc, circuit_of_static hst (select s.pub), circuit_of_static hst (select b.pub)],
      hsl, hsp, hso⟩
  | «public» step =>
    simp only [Instr.clear, simulateQ_publicImpl_pureHash, pure_bind] at ht hta htb
    rw [hpub] at ht
    cases hr : evalAt (fun x => (hash.lanes x).run) (step a.pub) with
    | none =>
      simp only [hr, Option.map_none, pure_inj] at hta
      subst hta
      simp at fa
    | some pub =>
      cases hrb : evalAt (fun x => (hash.lanes x).run) (step b.pub) with
      | none =>
        simp only [hrb, Option.map_none, pure_inj] at htb
        subst htb
        simp at fb
      | some pub' =>
        simp only [hr, hrb, Option.map_some, pure_inj] at ht hta htb
        subst ht hta htb
        exact ⟨hw, hc, hl, hp, rfl, ho, hf, hsh, hsc, hsl, hsp, hso⟩
  | and =>
    simp only [Instr.clear, pure_bind, pure_inj] at ht hta htb
    subst ht hta htb
    by_cases hlt : s.layer < depth s.circuits
    · have hla : a.layer < depth a.circuits := by rwa [← hl, ← hc]
      have hlb : b.layer < depth b.circuits := by rwa [← hsl, ← hsc]
      simp only [hlt, hla, hlb, ↓reduceIte]
      exact ⟨by simp [hw, hc, hl], hc, by simp [hl], hp, hpub, ho, hf, by simp [hsh, hsc, hsl], hsc,
        by simp [hsl], hsp, hso⟩
    · have hla : ¬ a.layer < depth a.circuits := by rwa [← hl, ← hc]
      have hlb : ¬ b.layer < depth b.circuits := by rwa [← hsl, ← hsc]
      simp only [hlt, hla, hlb, ↓reduceIte]
      exact ⟨hw, hc, by simp [hl], hp, hpub, ho, hf, hsh, hsc, by simp [hsl], hsp, hso⟩
  | out =>
    simp only [Instr.clear, pure_bind, pure_inj] at ht hta htb
    subst ht hta htb
    exact ⟨hw, hc, hl, by simp [hw, hc], hpub, ho, hf, hsh, hsc, hsl, by simp [hsh, hsc], hso⟩
  | rerand =>
    simp only [Instr.clear, pure_bind, pure_inj] at ht hta htb
    subst ht hta htb
    exact ⟨hw, hc, hl, hp, hpub, ho, hf, hsh, hsc, hsl, hsp, hso⟩
  | check =>
    simp only [Instr.clear, pure_bind, pure_inj] at ht hta htb
    subst ht hta htb
    exact ⟨hw, hc, hl, hp, hpub, ho, hf, hsh, hsc, hsl, hsp, hso⟩
  | «open» store =>
    simp only [Instr.clear, pure_bind, pure_inj] at ht hta htb
    subst ht hta htb
    exact ⟨rfl, rfl, rfl, rfl, by rw [hc, hpub, hp], by simp [ho, hp], rfl, rfl, rfl, rfl, rfl,
      by simp [hso, hsp]⟩

private theorem twoStates_clearFrom :
    ∀ (p : Program P), p.static = true → ∀ {s a b : ClearState P}, TwoStates s a b →
      ∀ {s' a' b' : ClearState P},
        p.clearFrom (pureHash (hs := hs) hash) dealer (some seeds) s = pure s' →
        p.clearFrom (pureHash (hs := hs) hash) dealer none a = pure a' →
        p.clearFrom (pureHash (hs := hs) hash) seeds none b = pure b' →
        a'.failed = false → b'.failed = false → TwoStates s' a' b'
  | [], _, _, _, _, h, _, _, _, hs', ha', hb', _, _ => by
    unfold Program.clearFrom at hs' ha' hb'
    simp only [List.foldlM_nil, pure_inj] at hs' ha' hb'
    subst hs' ha' hb'
    exact h
  | i :: p, hp, s, a, b, h, s', a', b', hs', ha', hb', fa, fb => by
    have hi : ∀ block select, i = Instr.input block select → block.static = true :=
      fun block select e => static_of_mem (p := i :: p) (select := select) hp (by simp [e])
    have hp' : Program.static p = true := by
      unfold Program.static at hp ⊢
      rw [List.all_cons, Bool.and_eq_true] at hp
      exact hp.2
    obtain ⟨t, ht⟩ := clearStep_pureHash (hs := hs) hash dealer (some seeds) s i
    obtain ⟨ta, hta⟩ := clearStep_pureHash (hs := hs) hash dealer none a i
    obtain ⟨tb, htb⟩ := clearStep_pureHash (hs := hs) hash seeds none b i
    rw [clearFrom_cons, ht, pure_bind] at hs'
    rw [clearFrom_cons, hta, pure_bind] at ha'
    rw [clearFrom_cons, htb, pure_bind] at hb'
    have nta : ta.failed = false := by
      cases e : ta.failed
      · rfl
      · rw [clearFrom_of_failed _ _ _ p ta e, pure_inj] at ha'
        rw [← ha', e] at fa
        exact fa
    have ntb : tb.failed = false := by
      cases e : tb.failed
      · rfl
      · rw [clearFrom_of_failed _ _ _ p tb e, pure_inj] at hb'
        rw [← hb', e] at fb
        exact fb
    exact twoStates_clearFrom p hp'
      (twoStates_step hash dealer seeds hi h ht hta htb nta ntb) hs' ha' hb' fa fb

/-- With a fixed hash, the shifts of an emulated run of a static program are the sums of the
openings of the clear evaluation on the seeds `dealer` and of the clear evaluation on the seeds
`seeds`, when neither aborts. -/
private theorem shifts_pureHash (p : Program P) (hp : p.static = true) (pub : P) {A B : ClearState P}
    (hA : p.clear (pureHash (hs := hs) hash) dealer pub = pure A)
    (hB : p.clear (pureHash (hs := hs) hash) seeds pub = pure B)
    (fA : A.failed = false) (fB : B.failed = false) :
    p.shifts (pureHash (hs := hs) hash) dealer seeds pub =
      pure (List.zipWith (List.zipWith (· + ·)) (A.openings.map (·.1)) (B.openings.map (·.1))) := by
  obtain ⟨S, hS⟩ := clearFrom_pureHash (hs := hs) hash dealer (some seeds) p (ClearState.start pub)
  have two := twoStates_clearFrom hash dealer seeds p hp
    (s := ClearState.start pub) (a := ClearState.start pub) (b := ClearState.start pub)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hS hA hB fA fB
  unfold Program.shifts
  rw [hS, pure_bind, ← two.openings, ← two.shadowOpenings, zipWith_map_map]

end Two

/-! ## The law of an emulated session -/

section Law

variable {Th : HashInput → HashOutput}

private theorem baseMpcInput_of_baseCache {b : HashInput} {v : HashOutput} (h : baseCache Th b = some v) :
    BaseMpcInput b := by
  by_contra hb
  simp [baseCache, hb] at h

/-- After the reads of the clear evaluations on the seeds of the dealer and on the seeds of the
emulation, the shifts of an emulated session are the leak of the output plus the openings on the
seeds of the emulation. -/
private theorem sessionShifts_eq_of_reads (F : MpcFamily C) (sep : F.Separated) (opens : F.OpensOutput Th)
    (hashT : Tsig.Hash C (OracleComp (unifSpec + StreamWorld HashSpec C)))
    (lanesQ : ∀ x, AllQueriesSatisfy (hashT.lanes x) (IsWorldHash HashSpec C))
    (prfQ : ∀ seed x, AllQueriesSatisfy (hashT.prf seed x) (IsWorldHash HashSpec C))
    (lanesTh : ∀ h : (t : (unifSpec + StreamWorld HashSpec C).Domain) →
        (unifSpec + StreamWorld HashSpec C).Range t,
      (∀ b, BaseMpcInput b → h (.inr (.inl b)) = Th b) →
        ∀ x, BaseMpcInput (lanesBytes x) → evalAt h (hashT.lanes x) = (fixedHash C Th).lanes x)
    (publicParam : PublicParam) (dealer seeds : C.Term → Seed) (request : F.Request)
    {w : World HashSpec C} (hw : baseCache Th ≤ w.1)
    {p₁ : F.Out × World HashSpec C}
    (h₁ : p₁ ∈ support ((simulateQ worldImpl (F.evaluate hashT publicParam dealer request)).run w))
    {p₂ : ClearState F.Pub × World HashSpec C}
    (h₂ : p₂ ∈ support ((simulateQ worldImpl
      ((F.program publicParam request).clear hashT seeds F.start)).run p₁.2))
    {p₃ : List (List Bit) × World HashSpec C}
    (h₃ : p₃ ∈ support ((simulateQ worldImpl
      ((F.program publicParam request).shifts hashT dealer seeds F.start)).run p₂.2)) :
    p₃.1 = List.zipWith (List.zipWith (· + ·)) (F.leak p₁.1) (p₂.1.openings.map (·.1)) := by
  have qC : ∀ (seeds' : C.Term → Seed) (second : Option (C.Term → Seed)),
      AllQueriesSatisfy ((F.program publicParam request).clearFrom hashT seeds' second
        (ClearState.start F.start)) (IsWorldHash HashSpec C) :=
    fun seeds' second => allQueries_clearFrom hashT lanesQ prfQ seeds' second _ _
  have qT : AllQueriesSatisfy (F.evaluate hashT publicParam dealer request) (IsWorldHash HashSpec C) := by
    unfold MpcFamily.evaluate
    rw [map_eq_bind_pure_comp]
    exact allQueriesSatisfy_bind (qC dealer none) fun _ => allQueriesSatisfy_pure _ _
  have qS : AllQueriesSatisfy ((F.program publicParam request).shifts hashT dealer seeds F.start)
      (IsWorldHash HashSpec C) :=
    allQueriesSatisfy_bind (qC dealer (some seeds)) fun _ => allQueriesSatisfy_pure _ _
  have l₂ := run_support_le _ _ _ h₂
  have l₃ := run_support_le _ _ _ h₃
  have l₁₃ : w ≤ p₃.2 := (run_support_le _ _ _ h₁).trans (l₂.trans l₃)
  have hc : ∀ x v, p₃.2.1 x = some v → worldAnswers p₃.2 (.inr (.inl x)) = v := worldAnswers_hash
  have eT := Settled.evalAt qT _ hc ((replays_of_allQueries qT w p₁ h₁).2.mono (l₂.trans l₃))
  have eC := Settled.evalAt (qC seeds none) _ hc ((replays_of_allQueries (qC seeds none) _ p₂ h₂).2.mono l₃)
  have eS := Settled.evalAt qS _ hc (replays_of_allQueries qS _ p₃ h₃).2
  set h := worldAnswers p₃.2
  set hh : Tsig.Hash C Id := ⟨fun x => evalAt h (hashT.lanes x), fun seed x => evalAt h (hashT.prf seed x),
    fun key x message J => evalAt h (hashT.mask key x message J)⟩ with hhDef
  have hmap : mapHash (fun {_} oa => simulateQ (fixImpl h) oa) hashT =
      pureHash (hs := StreamWorld HashSpec C) hh := by
    simp only [mapHash, TreeGeneration.pureHash, simulateQ_fixImpl, hhDef]
    rfl
  have vC : ∀ seeds', simulateQ (fixImpl h) ((F.program publicParam request).clear hashT seeds' F.start) =
      (F.program publicParam request).clear (pureHash hh) seeds' F.start := fun seeds' => by
    unfold Program.clear
    rw [simulateQ_clearFrom, hmap]
  have vS : simulateQ (fixImpl h) ((F.program publicParam request).shifts hashT dealer seeds F.start) =
      (F.program publicParam request).shifts (pureHash hh) dealer seeds F.start := by
    unfold Program.shifts
    rw [simulateQ_bind, simulateQ_clearFrom, hmap]
    simp only [simulateQ_pure]
  obtain ⟨A, hA⟩ := clearFrom_pureHash (hs := StreamWorld HashSpec C) hh dealer none
    (F.program publicParam request) (ClearState.start F.start)
  obtain ⟨B, hB⟩ := clearFrom_pureHash (hs := StreamWorld HashSpec C) hh seeds none
    (F.program publicParam request) (ClearState.start F.start)
  have fA : A.failed = false := sep.not_failed _ dealer none publicParam request _ rfl A (by
    rw [hA]; exact mem_support_pure_iff _ _ |>.2 rfl)
  have fB : B.failed = false := sep.not_failed _ seeds none publicParam request _ rfl B (by
    rw [hB]; exact mem_support_pure_iff _ _ |>.2 rfl)
  -- The openings on the seeds of the dealer are the leak of the output.
  have hth : ∀ b, BaseMpcInput b → h (.inr (.inl b)) = Th b := fun b hb =>
    hc b (Th b) (baseCache_le_apply Th (hw.trans l₁₃.1) hb)
  have agree : ∀ x v, baseCache Th (lanesBytes x) = some v → hh.lanes x = (fixedHash C Th).lanes x :=
    fun x _ hv => lanesTh h hth x (baseMpcInput_of_baseCache hv)
  have hmapPure : mapHash (fun {_} oa => Dkg.liftStreams (C := C) oa) (pureHash (hs := HashSpec) hh) =
      pureHash (hs := StreamWorld HashSpec C) hh := by
    simp only [mapHash, TreeGeneration.pureHash, Dkg.liftStreams, simulateQ_pure]
  have lifted : Dkg.liftStreams (C := C)
      ((F.program publicParam request).clear (pureHash (hs := HashSpec) hh) dealer F.start) = pure A := by
    rw [liftStreams_clear, hmapPure]
    exact hA
  have leak : A.openings.map (·.1) = F.leak (F.output A.pub) := by
    have o := congrArg (Dkg.liftStreams (C := C)) (opens hh agree publicParam dealer request)
    rw [liftStreams_isMonadHom.map_map, liftStreams_isMonadHom.map_map, lifted, map_pure,
      map_pure] at o
    exact (pure_inj _ _).1 o
  have t₁ : p₁.1 = F.output A.pub := by
    have v : simulateQ (fixImpl h) (F.evaluate hashT publicParam dealer request) =
        pure (F.output A.pub) := by
      unfold MpcFamily.evaluate
      rw [simulateQ_map, vC]
      unfold Program.clear
      rw [hA, map_pure]
    rw [simulateQ_fixImpl, eT] at v
    exact (pure_inj _ _).1 v
  have t₂ : p₂.1 = B := by
    have v := vC seeds
    rw [simulateQ_fixImpl] at v
    unfold Program.clear at v
    rw [eC, hB] at v
    exact (pure_inj _ _).1 v
  have t₃ : p₃.1 = List.zipWith (List.zipWith (· + ·)) (A.openings.map (·.1))
      (B.openings.map (·.1)) := by
    have v := vS
    rw [simulateQ_fixImpl, eS, shifts_pureHash hh dealer seeds _ (F.proper publicParam request).1
      F.start hA hB fA fB] at v
    exact (pure_inj _ _).1 v
  rw [t₃, t₁, t₂, leak]

/-- From a world that caches `Th`, an emulated session and the dealer with its simulator have the
same law in every context. The simulator uses the output to determine the openings. -/
private theorem sessionShifts_lawEq (F : MpcFamily C) (sep : F.Separated) (opens : F.OpensOutput Th)
    (hashT : Tsig.Hash C (OracleComp (unifSpec + StreamWorld HashSpec C)))
    (lanesQ : ∀ x, AllQueriesSatisfy (hashT.lanes x) (IsWorldHash HashSpec C))
    (prfQ : ∀ seed x, AllQueriesSatisfy (hashT.prf seed x) (IsWorldHash HashSpec C))
    (lanesTh : ∀ h : (t : (unifSpec + StreamWorld HashSpec C).Domain) →
        (unifSpec + StreamWorld HashSpec C).Range t,
      (∀ b, BaseMpcInput b → h (.inr (.inl b)) = Th b) →
        ∀ x, BaseMpcInput (lanesBytes x) → evalAt h (hashT.lanes x) = (fixedHash C Th).lanes x)
    (publicParam : PublicParam) (dealer seeds : C.Term → Seed) (request : F.Request)
    {γ : Type} (P : List (List Bit) → γ) :
    LawEq (ThCached (C := C) Th)
      ((F.program publicParam request).shifts hashT dealer seeds F.start >>= fun shifts =>
        pure (P shifts))
      (F.evaluate hashT publicParam dealer request >>= fun out =>
        (F.program publicParam request).clear hashT seeds F.start >>= fun clear =>
          pure (P (List.zipWith (List.zipWith (· + ·)) (F.leak out) (clear.openings.map (·.1))))) := by
  have key := lawEq_of_reads (good := ThCached (C := C) Th)
    (F.evaluate hashT publicParam dealer request)
    ((F.program publicParam request).clear hashT seeds F.start)
    ((F.program publicParam request).shifts hashT dealer seeds F.start)
    (fun out clear => List.zipWith (List.zipWith (· + ·)) (F.leak out) (clear.openings.map (·.1))) P
    (fun _ hw _ h₁ _ h₂ _ h₃ => sessionShifts_eq_of_reads F sep opens hashT lanesQ prfQ lanesTh
      publicParam dealer seeds request hw h₁ h₂ h₃)
  exact key

/-- For a separated family that opens only its output, an emulated session and the dealer with
the simulator have one law in each context, in the world with the hidden streams. -/
theorem MpcFamily.Separated.hiddenPartiesLawEq {E : Type} [Field E] [Algebra Bit E]
    {F : MpcFamily C} (sep : F.Separated) (opens : F.OpensOutput Th) (aes : Aes)
    (K : Constants C E) (mode : ReshareMode) : HiddenPartiesLawEq aes Th K F mode := by
  intro D dealer seeds keys session request
  exact sessionShifts_lawEq F sep opens (liftedHash aes) (liftedHash_lanesQ aes)
    (liftedHash_prfQ aes) (liftedHash_lanesTh aes) (gameParam D keys) dealer seeds request
    fun shifts i => emulatedSessionParty F (hiddenHash (romHash C aes) D) K mode D shifts session i
      (keys i) request

end Law

end ThresholdLeanXmss.Mpc
