module

public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.HopFacts
public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.Attach

/-!
# Hop 3: `f` first

`fiberLaw` and `fiberHop` prove `FiberLaw` and `FiberHop`.

A hash output is its low half and its high half. `programmed` keeps the high half.

The two stopped runs are one function of the master key and of the table of the slots.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Tprf

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.SufCma (randomOracleModel runIn)
open EthLib.Cryptography.Hash.Keccak (Lanes2 digestEquiv)
open Tsig (Point)

variable {C : Committee}

/-! ## The halves of a hash output -/

/-- The low half of a hash output is its first 16 bytes. -/
theorem lowHalf_bytes (output : HashOutput) (k : ℕ) (hk : k < 16) :
    (lowHalf output).bytes[k] = (digestEquiv output)[k]'(Nat.lt_trans hk (by decide)) := by
  have hsize : 0 + 16 ≤ (⟨(digestEquiv output).toArray⟩ : ByteArray).size := by
    simp [ByteArray.size, Hash.Keccak.DIGEST_LEN_256]
  unfold lowHalf
  simp only [Lanes2.bytes_read _ 0 hsize, EthLib.Base.readBytes_eq_ofFn_data, Vector.getElem_ofFn, Nat.zero_add]
  rfl

/-- A second programming keeps only the high half of the first. -/
theorem programmed_programmed (value value' : Digest) (rest : HashOutput) :
    programmed value (programmed value' rest) = programmed value rest := by
  unfold programmed
  refine congrArg _ (Vector.ext fun k hk => ?_)
  refine (Vector.getElem_ofFn ..).trans (Eq.trans ?_ (Vector.getElem_ofFn ..).symm)
  dsimp only
  split_ifs with h
  · rfl
  · simp only [Equiv.apply_symm_apply]
    exact (Vector.getElem_ofFn ..).trans (by simp only [h, ↓reduceDIte])

/-- A hash output programmed with its own low half is the hash output. -/
theorem programmed_lowHalf (output : HashOutput) : programmed (lowHalf output) output = output := by
  unfold programmed
  refine (congrArg digestEquiv.symm (Vector.ext fun k hk => ?_)).trans (digestEquiv.symm_apply_apply output)
  refine (Vector.getElem_ofFn ..).trans ?_
  dsimp only
  split_ifs with h
  · exact lowHalf_bytes output k h
  · rfl

/-- The sum with one digest is an involution. -/
theorem xor_xor_cancel_left (a b : Digest) : Tsig.xor a (Tsig.xor a b) = b := by
  cases a
  cases b
  simp [Tsig.xor]

/-- `Tsig.lanes2` as a bijection. -/
def lanes2Equiv : BitVec 128 ≃ Lanes2 := Equiv.ofBijective Tsig.lanes2 HashSig.ofDigestLanes_bijective

/-- A uniform draw and then the second draw forgotten is the first draw. -/
theorem prEvent_uniform_pair_fst {α β : Type} [SampleableType α] [SampleableType β] (p : α → Prop) :
    Pr{let z ← $ᵗ (α × β)}[p z.1] = Pr{let x ← $ᵗ α}[p x] := by
  have h : (Prod.fst <$> ($ᵗ (α × β) : ProbComp (α × β))) =ᵈ ($ᵗ α : ProbComp α) := by
    rw [SampleableType.uniformSample_prod_eq_bind]
    simp only [map_bind, map_pure]
    refine (EvalDistEq.bind_right _ fun a => EvalDistEq.bind_const _ _).trans ?_
    rw [bind_pure]
  rw [← prEvent_map]
  exact h.prEvent_eq p

/-! ## The change of variables of `fiberSlots` -/

/-- The terms have a first term. -/
theorem exists_head : ∃ T₀ : C.Term, C.terms.head? = some T₀ := by
  obtain ⟨T, -⟩ := exists_term_superset (C := C) ∅ (Nat.zero_le _)
  cases h : C.terms with
  | nil => exact absurd (h ▸ Finset.mem_toList.mpr (Finset.mem_univ T) : T ∈ ([] : List C.Term)) (by simp)
  | cons T₀ _ => exact ⟨T₀, rfl⟩

/-- The sum of the low halves of the terms other than the first term `T₀`. -/
def restSum (T₀ : C.Term) (low : C.Term → Digest) : Digest :=
  ((C.terms.filter (· ≠ T₀)).map low).foldl Tsig.xor ⟨0, 0⟩

/-- The sum of all terms is the first term and the rest. -/
theorem termSum_split {T₀ : C.Term} (hT₀ : C.terms.head? = some T₀) (low : C.Term → Digest) :
    termSum low = Tsig.xor (low T₀) (restSum T₀ low) := by
  have hnodup : C.terms.Nodup := Finset.nodup_toList _
  unfold termSum restSum
  revert hT₀ hnodup
  generalize C.terms = terms
  intro hT₀ hnodup
  cases terms with
  | nil => simp at hT₀
  | cons T rest =>
    obtain rfl : T = T₀ := by simpa using hT₀
    have hfilter : (T :: rest).filter (· ≠ T) = rest := by
      rw [List.filter_cons_of_neg (by simp), List.filter_eq_self]
      intro T' hT'
      exact decide_eq_true fun h => (List.nodup_cons.mp hnodup).1 (h ▸ hT')
    rw [hfilter, List.map_cons, List.foldl_cons, foldl_xor, digest_zero_xor]

/-- The rest sum reads only the terms other than `T₀`. -/
theorem restSum_congr (T₀ : C.Term) {low low' : C.Term → Digest} (h : ∀ T, T ≠ T₀ → low T = low' T) :
    restSum T₀ low = restSum T₀ low' := by
  unfold restSum
  congr 1
  exact List.map_congr_left fun T hT => h T (by simpa using (List.mem_filter.mp hT).2)

/-- `fiberSlots` at the first term. -/
theorem fiberSlots_head {T₀ : C.Term} (hT₀ : C.terms.head? = some T₀) (f : Point → Digest)
    (u : C.Term × Point → HashOutput) (x : Point) :
    fiberSlots f u (T₀, x) = programmed (Tsig.xor (f x) (restSum T₀ fun T => lowHalf (u (T, x)))) (u (T₀, x)) := by
  simp only [fiberSlots, hT₀, ↓reduceIte, restSum]
  rw [foldl_xor]

/-- `fiberSlots` at another term. -/
theorem fiberSlots_ne {T₀ : C.Term} (hT₀ : C.terms.head? = some T₀) (f : Point → Digest)
    (u : C.Term × Point → HashOutput) {T : C.Term} (hT : T ≠ T₀) (x : Point) :
    fiberSlots f u (T, x) = u (T, x) := by
  simp only [fiberSlots, hT₀, Option.some.injEq]
  simp only [Ne.symm hT, ↓reduceIte]

/-- The change of variables of `fiberSlots`, with the old low half of the first term kept beside
the table, is a bijection. At each point the low half of the first term becomes the value of `f`. -/
theorem fiberLaw : FiberLaw C := by
  intro p
  obtain ⟨T₀, hT₀⟩ := exists_head (C := C)
  let G : (Point → BitVec 128) → (C.Term × Point → HashOutput) →
      (C.Term × Point → HashOutput) × (Point → BitVec 128) := fun f u =>
    (fiberSlots (fun x => Tsig.lanes2 (f x)) u, fun x => lanes2Equiv.symm (lowHalf (u (T₀, x))))
  have hG : Function.Bijective (Function.uncurry G) := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun z => (fun x => lanes2Equiv.symm (termSum fun T => lowHalf (z.1 (T, x))),
        fun slot => if slot.1 = T₀ then programmed (Tsig.lanes2 (z.2 slot.2)) (z.1 slot) else z.1 slot), ?_, ?_⟩
    · rintro ⟨f, u⟩
      refine Prod.ext (funext fun x => ?_) (funext fun ⟨T, x⟩ => ?_)
      · simp only [Function.uncurry_apply_pair, G]
        rw [fiberSum (C := C) (fun x => Tsig.lanes2 (f x)) u x]
        exact lanes2Equiv.symm_apply_apply (f x)
      · simp only [Function.uncurry_apply_pair, G]
        by_cases hT : T = T₀
        · subst hT
          have hv : Tsig.lanes2 (lanes2Equiv.symm (lowHalf (u (T, x)))) = lowHalf (u (T, x)) :=
            lanes2Equiv.apply_symm_apply _
          simp only [↓reduceIte]
          rw [hv, fiberSlots_head hT₀, programmed_programmed, programmed_lowHalf]
        · simp only [hT, ↓reduceIte]
          rw [fiberSlots_ne hT₀ _ _ hT]
    · rintro ⟨u', w⟩
      have hagree : ∀ x T, T ≠ T₀ → (if T = T₀ then programmed (Tsig.lanes2 (w x)) (u' (T, x)) else u' (T, x)) =
          u' (T, x) := fun x T hT => by simp only [hT, ↓reduceIte]
      refine Prod.ext (funext fun ⟨T, x⟩ => ?_) (funext fun x => ?_)
      · simp only [Function.uncurry_apply_pair, G]
        by_cases hT : T = T₀
        · subst hT
          have hv : Tsig.lanes2 (lanes2Equiv.symm (termSum fun T' => lowHalf (u' (T', x)))) =
              termSum fun T' => lowHalf (u' (T', x)) := lanes2Equiv.apply_symm_apply _
          rw [fiberSlots_head hT₀, hv, restSum_congr T (fun T' hT' => congrArg lowHalf (hagree x T' hT')),
            termSum_split hT₀, digest_xor_cancel]
          simp only [↓reduceIte]
          rw [programmed_programmed, programmed_lowHalf]
        · rw [fiberSlots_ne hT₀ _ _ hT]
          simp only [hT, ↓reduceIte]
      · simp only [Function.uncurry_apply_pair, G, ↓reduceIte, lowHalf_programmed _ _]
        exact lanes2Equiv.symm_apply_apply (w x)
  have hpair := SampleableType.prEvent_uniformSample_pair_of_bijective hG
    fun z => p (fun x => termSum fun T => lowHalf (z.1 (T, x)), z.1)
  have hsum : ∀ (f : Point → BitVec 128) (u : C.Term × Point → HashOutput),
      (fun x => termSum fun T => lowHalf (fiberSlots (fun x => Tsig.lanes2 (f x)) u (T, x))) =
        fun x => Tsig.lanes2 (f x) :=
    fun f u => funext fun x => fiberSum (C := C) (fun x => Tsig.lanes2 (f x)) u x
  rw [← prEvent_uniform_pair_fst (β := Point → BitVec 128) (fun u => p (fun x => termSum fun T => lowHalf (u (T, x)), u)),
    ← hpair]
  simp only [G, hsum]

/-! ## State maps that commute with a program -/

/-- A state map `Φ` takes the program `x` to the program `y` if `y` from `Φ s` is `x` from `s`, with
`Φ` on its end state. -/
def Commutes {σ τ α : Type} (Φ : σ → τ) (x : StateT σ RomComp α) (y : StateT τ RomComp α) : Prop :=
  ∀ s, y.run (Φ s) = (fun r => (r.1, Φ r.2)) <$> x.run s

theorem Commutes.pure {σ τ α : Type} (Φ : σ → τ) (a : α) :
    Commutes Φ (pure a : StateT σ RomComp α) (pure a : StateT τ RomComp α) :=
  fun s => by simp

theorem Commutes.bind {σ τ α β : Type} {Φ : σ → τ} {x : StateT σ RomComp α} {y : StateT τ RomComp α}
    {f : α → StateT σ RomComp β} {g : α → StateT τ RomComp β}
    (hx : Commutes Φ x y) (hf : ∀ a, Commutes Φ (f a) (g a)) : Commutes Φ (x >>= f) (y >>= g) := fun s => by
  rw [StateT.run_bind, StateT.run_bind, hx, bind_map_left, map_bind]
  exact bind_congr fun r => hf r.1 r.2

theorem Commutes.map {σ τ α β : Type} {Φ : σ → τ} {x : StateT σ RomComp α} {y : StateT τ RomComp α}
    (h : α → β) (hx : Commutes Φ x y) : Commutes Φ (h <$> x) (h <$> y) := fun s => by
  rw [StateT.run_map, StateT.run_map, hx, Functor.map_map, Functor.map_map]

theorem Commutes.mapM {σ τ α β : Type} {Φ : σ → τ} {f : α → StateT σ RomComp β} {g : α → StateT τ RomComp β}
    (hf : ∀ a, Commutes Φ (f a) (g a)) : ∀ l : List α, Commutes Φ (l.mapM f) (l.mapM g)
  | [] => by simpa using Commutes.pure Φ ([] : List β)
  | a :: l => by
    rw [List.mapM_cons, List.mapM_cons]
    exact (hf a).bind fun b => (Commutes.mapM hf l).bind fun bs => Commutes.pure Φ _

/-- `Eval'` on two hashes whose calls commute commutes. -/
theorem Commutes.evalShare {σ τ : Type} {Φ : σ → τ} {read : HashInput → StateT σ RomComp HashOutput}
    {read' : HashInput → StateT τ RomComp HashOutput} (hread : ∀ input, Commutes Φ (read input) (read' input))
    (keys : OperatorKeys C) (i : C.Party) (J : C.Quorum) (x : Point) (ec : Message) :
    Commutes Φ
      (Tprf.evalShare (Tsig.Hash.ofBytes (fun _ => Pure.pure ⟨0, 0, 0, 0⟩)
        fun input => digestEquiv <$> read (EthLib.Base.listEquivByteArray.symm input)) keys i J x ec)
      (Tprf.evalShare (Tsig.Hash.ofBytes (fun _ => Pure.pure ⟨0, 0, 0, 0⟩)
        fun input => digestEquiv <$> read' (EthLib.Base.listEquivByteArray.symm input)) keys i J x ec) := by
  simp only [Tprf.evalShare, Tsig.eval, Tsig.Hash.ofBytes]
  exact (Commutes.mapM (fun T => ((hread _).map _).map _) _).bind fun _ =>
    (Commutes.mapM (fun j => ((hread _).map _).map _) _).bind fun _ => Commutes.pure Φ _

/-- A state map between two worlds with a private table that keeps the master key and commutes with
each read, with `value` and with `expose`. -/
structure TableWorld.Map (A B : TableWorld C) where
  map : A.State → B.State
  master : ∀ s, B.master (map s) = A.master s
  read : ∀ input, Commutes map (A.read input) (B.read input)
  value : ∀ x, Commutes map (A.value A.hash x) (B.value B.hash x)
  expose : ∀ log point, Commutes map (A.expose log point) (B.expose log point)

/-- The map on the states of the stopped experiment. -/
def TableWorld.Map.stopped {A B : TableWorld C} (Φ : A.Map B) :
    A.world.State × Option (Stop C) → B.world.State × Option (Stop C) :=
  fun st => ((Φ.map st.1.1, st.1.2), st.2)

/-- One step of a world with a private table commutes with a map. -/
theorem TableWorld.Map.step {A B : TableWorld C} (Φ : A.Map B) (s : A.State) (log : Log C)
    (t : (DistinguisherSpec C).Domain) :
    B.step (Φ.map s, log) t = (fun r => (r.1, Φ.map r.2.1, r.2.2)) <$> A.step (s, log) t := by
  rcases t with (n | input) | (i | ⟨i, J, x, ec⟩ | x)
  · simp [TableWorld.step]
  · by_cases ht : Tagged input
    · simp only [TableWorld.step, ht, ↓reduceIte, Φ.read input s, Functor.map_map]
    · simp [TableWorld.step, ht]
  · rcases h : log.step true (.corrupt i) with _ | next
    · simp [TableWorld.step, h]
    · simp [TableWorld.step, h, Φ.expose next none s, Φ.master]
  · rcases h : log.step true (.eval i J x ec) with _ | next
    · simp [TableWorld.step, h]
    · simp only [TableWorld.step, h, Φ.expose next (some x) s, bind_map_left, map_bind, Φ.master,
        TableWorld.hash]
      refine bind_congr fun r => ?_
      rw [Commutes.evalShare Φ.read _ i J x ec r.2]
      simp
  · simp only [TableWorld.step, Φ.value x s, Functor.map_map]

/-- The choice of a witness depends only on the predicate. -/
theorem choose_congr {α : Type} {p q : α → Prop} (h : p = q) (hp : ∃ x, p x) (hq : ∃ x, q x) :
    hp.choose = hq.choose := by
  subst h
  rfl

/-- One step of the stopped experiment commutes with a map. -/
theorem TableWorld.Map.stoppedStep {A B : TableWorld C} (Φ : A.Map B) (st : A.world.State × Option (Stop C))
    (t : (DistinguisherSpec C).Domain) :
    B.world.stoppedStep (Φ.stopped st) t = (fun r => (r.1, Φ.stopped r.2)) <$> A.world.stoppedStep st t := by
  have hseeds : B.world.seeds (Φ.stopped st).1 = A.world.seeds st.1 := congrArg MasterKey.seeds (Φ.master st.1.1)
  have hstep : B.world.step (Φ.stopped st).1 t =
      (fun r => (r.1, (Φ.stopped (r.2, none)).1)) <$> A.world.step st.1 t := Φ.step st.1.1 st.1.2 t
  unfold World.stoppedStep
  by_cases h1 : st.2.isSome = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (show (Φ.stopped st).2.isSome = true from h1)),
      ite_eq_left_of_eq_true _ _ (eq_true h1), map_pure]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬(Φ.stopped st).2.isSome = true from h1)),
    ite_eq_right_of_eq_false _ _ (eq_false h1)]
  by_cases h2 : ∃ T, HitAt (A.world.seeds st.1) (A.world.corrupt st.1) T t
  · have h2' : ∃ T, HitAt (B.world.seeds (Φ.stopped st).1) (B.world.corrupt (Φ.stopped st).1) T t := by
      rw [hseeds]
      exact h2
    rw [dite_eq_left_of_eq_true (eq_true h2'), dite_eq_left_of_eq_true (eq_true h2), map_pure,
      choose_congr (by rw [hseeds]; rfl) (of_eq_true (eq_true h2')) (of_eq_true (eq_true h2))]
    rfl
  · have h2' : ¬∃ T, HitAt (B.world.seeds (Φ.stopped st).1) (B.world.corrupt (Φ.stopped st).1) T t := by
      rw [hseeds]
      exact h2
    rw [dite_eq_right_of_eq_false (eq_false h2'), dite_eq_right_of_eq_false (eq_false h2), hstep, Functor.map_map,
      Functor.map_map]
    rfl

/-- The stopped run commutes with a map. -/
theorem TableWorld.Map.run {A B : TableWorld C} (Φ : A.Map B) {α : Type} (oa : OracleComp (DistinguisherSpec C) α)
    (st : A.world.State × Option (Stop C)) :
    (simulateQ B.world.stoppedImpl oa).run (Φ.stopped st) =
      (fun r => (r.1, Φ.stopped r.2)) <$> (simulateQ A.world.stoppedImpl oa).run st := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, World.stoppedImpl, StateT.run_mk,
      Φ.stoppedStep st t, bind_map_left, map_bind]
    exact bind_congr fun r => ih r.1 r.2

/-- The stopped experiment from a start state commutes with a map. -/
theorem TableWorld.Map.stoppedFrom {A B : TableWorld C} (Φ : A.Map B) {α : Type}
    (oa : OracleComp (DistinguisherSpec C) α) (s : A.State) (log : Log C) :
    B.world.stoppedFrom oa (Φ.map s, log) = A.world.stoppedFrom oa (s, log) := by
  have hstart : ((((Φ.map s, log) : B.world.State), B.world.startStop (Φ.map s, log)) :
      B.world.State × Option (Stop C)) = Φ.stopped ((s, log), A.world.startStop (s, log)) := by
    simp only [TableWorld.Map.stopped, World.startStop, TableWorld.world, Φ.master]
    rfl
  have h := Φ.run oa ((s, log), A.world.startStop (s, log))
  rw [← hstart] at h
  change (fun r => (r.1, r.2.2)) <$> (simulateQ B.world.stoppedImpl oa).run ((Φ.map s, log), B.world.startStop (Φ.map s, log)) =
    (fun r => (r.1, r.2.2)) <$> (simulateQ A.world.stoppedImpl oa).run ((s, log), A.world.startStop (s, log))
  rw [h, Functor.map_map]
  rfl

/-- A lifted uniform draw at the start of an experiment in the random-oracle model is a draw of
`ProbComp`. -/
theorem runIn_liftM_bind {α β : Type} (pc : ProbComp α) (rest : α → RomComp β) :
    runIn (randomOracleModel HashSpec) ((liftM pc : RomComp α) >>= rest) =
      pc >>= fun a => runIn (randomOracleModel HashSpec) (rest a) := by
  show (Pure.pure ∅ >>= fun c => (simulateQ romHandler ((liftM pc : RomComp α) >>= rest)).run' c) =
    pc >>= fun a => Pure.pure ∅ >>= fun c => (simulateQ romHandler (rest a)).run' c
  simp only [pure_bind]
  rw [simulateQ_bind]
  exact roSim.run'_liftM_bind _ pc _ ∅

/-! ## Hop 3 on the eager worlds -/

/-- The eager state with `f` replaced by the sums of the slots. -/
def eagerFix (e : EagerState C) : EagerState C := { e with f := fun x => termSum fun T => lowHalf (e.slots (T, x)) }

/-- A read of an eager world commutes with `eagerFix`. -/
theorem eager_read_commutes (b : Bool) (input : HashInput) (e : EagerState C) :
    ((eagerWorld C b).read input).run (eagerFix e) =
      (fun r => (r.1, eagerFix r.2)) <$> ((eagerWorld C false).read input).run e := by
  dsimp only [eagerWorld, StateT.run_mk]
  rcases h : slotOf e.master.seeds input with _ | slot
  · simp only [eagerFix, h, Functor.map_map]
  · simp [eagerFix, h]

/-- `value` of an eager world commutes with `eagerFix`. -/
theorem eager_value_commutes (b : Bool) (x : Point) (e : EagerState C) :
    ((eagerWorld C b).value (eagerWorld C b).hash x).run (eagerFix e) =
      (fun r => (r.1, eagerFix r.2)) <$> ((eagerWorld C false).value (eagerWorld C false).hash x).run e := by
  cases b <;> simp [eagerWorld, eagerFix]

/-- `eagerFix` from the eager world with no `fiber` to an eager world. Neither world reads `f`,
except `value` with `fiber`, and there `eagerFix` puts the sum of the slots in `f`. -/
def eagerMap (C : Committee) (b : Bool) : (eagerWorld C false).Map (eagerWorld C b) where
  map := eagerFix
  master _ := rfl
  read input e := eager_read_commutes b input e
  value x e := eager_value_commutes b x e
  expose _ _ _ := rfl

/-- A start state of the eager worlds with the table `slots` and `f` the sums of the slots. -/
def slotState (master : MasterKey C) (slots : C.Term × Point → HashOutput) : EagerState C :=
  eagerFix ⟨master, fun _ => ⟨0, 0⟩, slots, fun _ => none⟩

/-- The experiment of an eager world, as a draw of the start values and then the stopped run. -/
theorem eager_run (b : Bool) {α : Type} (oa : OracleComp (DistinguisherSpec C) α) :
    (eagerWorld C b).world.run oa =
      sampleMasterKey >>= fun master => $ᵗ (Point → BitVec 128) >>= fun f => $ᵗ (C.Term × Point → HashOutput) >>=
        fun u => runIn (randomOracleModel HashSpec) ((eagerWorld C b).world.stoppedFrom oa (eagerState b master f u, Log.empty)) := by
  simp only [World.run, TableWorld.world, eagerWorld, bind_map_left, bind_assoc, pure_bind, runIn_liftM_bind]

/-- The stopped run of an eager world reads only the master key and the table of the slots. -/
theorem eager_stoppedFrom (b : Bool) {α : Type} (oa : OracleComp (DistinguisherSpec C) α) (master : MasterKey C)
    (f : Point → BitVec 128) (u : C.Term × Point → HashOutput) :
    (eagerWorld C b).world.stoppedFrom oa (eagerState b master f u, Log.empty) =
      (eagerWorld C false).world.stoppedFrom oa (slotState master (eagerState b master f u).slots, Log.empty) := by
  cases b
  · exact ((eagerMap C false).stoppedFrom oa (eagerState false master f u) Log.empty).symm
  · have hfix : eagerState true master f u = eagerFix (eagerState true master f u) := by
      simp only [eagerState, eagerFix, ↓reduceIte, EagerState.mk.injEq, true_and, and_true]
      funext x
      exact (fiberSum (C := C) (fun x => Tsig.lanes2 (f x)) u x).symm
    calc (eagerWorld C true).world.stoppedFrom oa (eagerState true master f u, Log.empty)
        _ = (eagerWorld C true).world.stoppedFrom oa ((eagerMap C true).map (eagerState true master f u), Log.empty) :=
          congrArg (fun s => (eagerWorld C true).world.stoppedFrom oa (s, Log.empty)) hfix
        _ = (eagerWorld C false).world.stoppedFrom oa (eagerState true master f u, Log.empty) :=
          (eagerMap C true).stoppedFrom oa _ Log.empty
        _ = _ := ((eagerMap C false).stoppedFrom oa (eagerState true master f u) Log.empty).symm

/-- The experiment of an eager world as a function of the master key and of the table of the
slots. -/
theorem eager_run_slots (b : Bool) {α : Type} (oa : OracleComp (DistinguisherSpec C) α) :
    (eagerWorld C b).world.run oa =
      sampleMasterKey >>= fun master => $ᵗ (Point → BitVec 128) >>= fun f => $ᵗ (C.Term × Point → HashOutput) >>=
        fun u => runIn (randomOracleModel HashSpec)
          ((eagerWorld C false).world.stoppedFrom oa (slotState master (eagerState b master f u).slots, Log.empty)) := by
  rw [eager_run]
  exact bind_congr fun master => bind_congr fun f => bind_congr fun u =>
    congrArg (runIn (randomOracleModel HashSpec)) (eager_stoppedFrom b oa master f u)

/-- `fiberLaw` under a continuation that reads the table of the slots. -/
theorem evalDistEq_fiber {β : Type} (K : (C.Term × Point → HashOutput) → ProbComp β) :
    ($ᵗ (Point → BitVec 128) >>= fun f => $ᵗ (C.Term × Point → HashOutput) >>= fun u =>
        K (fiberSlots (fun x => Tsig.lanes2 (f x)) u)) =ᵈ
      ($ᵗ (Point → BitVec 128) >>= fun _ => $ᵗ (C.Term × Point → HashOutput) >>= fun u => K u) := by
  have hlaw : ($ᵗ (Point → BitVec 128) >>= fun f => $ᵗ (C.Term × Point → HashOutput) >>= fun u =>
        (pure (fiberSlots (fun x => Tsig.lanes2 (f x)) u) : ProbComp _)) =ᵈ
      ($ᵗ (Point → BitVec 128) >>= fun _ => $ᵗ (C.Term × Point → HashOutput) >>= fun u => (pure u : ProbComp _)) := by
    refine EvalDistEq.of_forall_prEvent_eq fun q => ?_
    have h := fiberLaw (C := C) (fun z => q z.2)
    simp only [prEvent_norm] at h ⊢
    rw [h, OracleComp.prEvent_bind_const]
  have e1 : ($ᵗ (Point → BitVec 128) >>= fun f => $ᵗ (C.Term × Point → HashOutput) >>= fun u =>
      K (fiberSlots (fun x => Tsig.lanes2 (f x)) u)) =
      ($ᵗ (Point → BitVec 128) >>= fun f => $ᵗ (C.Term × Point → HashOutput) >>= fun u =>
        (pure (fiberSlots (fun x => Tsig.lanes2 (f x)) u) : ProbComp _)) >>= K := by
    simp only [bind_assoc, pure_bind]
  have e2 : ($ᵗ (Point → BitVec 128) >>= fun _ => $ᵗ (C.Term × Point → HashOutput) >>= fun u => K u) =
      ($ᵗ (Point → BitVec 128) >>= fun _ => $ᵗ (C.Term × Point → HashOutput) >>= fun u =>
        (pure u : ProbComp _)) >>= K := by
    simp only [bind_assoc, pure_bind]
  rw [e1, e2]
  exact hlaw.bind_left K

/-- Hop 3 holds. -/
theorem fiberHop (C : Committee) : FiberHop C := by
  intro α oa p
  have key : (eagerWorld C false).world.run oa =ᵈ (eagerWorld C true).world.run oa := by
    rw [eager_run_slots false, eager_run_slots true]
    exact EvalDistEq.bind_right _ fun master =>
      (evalDistEq_fiber fun slots => runIn (randomOracleModel HashSpec)
        ((eagerWorld C false).world.stoppedFrom oa (slotState master slots, Log.empty))).symm
  exact key.prEvent_eq _

end ThresholdLeanXmss.Tprf
