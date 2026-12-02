module

public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.ChargeCollision

/-!
# The steps of the shadow execution

`FirstHitShadow` runs the eager world with each value `s` of the seed of one term `T`.
`reseedState T master₀ s` puts the master key `master₀` with the seed `s` at `T` into a state.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Tprf.Charge

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.Hash.Keccak (Lanes2 Lanes4 digestEquiv)
open EthLib.Base (listEquivByteArray)
open Tsig (Point Hash prfInput maskInput)

variable {C : Committee}

/-- The eager world without `fiber`, as a reducible structure. It is `eagerWorld C false` by
`rfl`. -/
abbrev eagerW (C : Committee) : TableWorld C where
  State := EagerState C
  init := (eagerWorld C false).init
  master st := st.master
  read input := StateT.mk fun st =>
    match slotOf st.master.seeds input with
    | some slot => pure (st.slots slot, st)
    | none => (fun r => (r.1, { st with table := r.2 })) <$> sampleAt st.table input
  value _ x := do
    let st ← get
    pure (termSum fun T => lowHalf (st.slots (T, x)))
  expose _ _ := pure ()

/-! ## Candidates and hits -/

/-- A tagged hash call of the distinguisher with the bytes of the seed value `s` at the place of the
key. -/
def Candidate (s : BitVec 256) : (DistinguisherSpec C).Domain → Prop
  | .inl (.inr input) => Tagged input ∧ keyBytes input = (Tsig.lanes4 s).bytes.toList
  | _ => False

/-- One query is a candidate for at most one seed value. -/
theorem candidate_unique {s s' : BitVec 256} {t : (DistinguisherSpec C).Domain} (h : Candidate s t)
    (h' : Candidate s' t) : s = s' := by
  rcases t with ((_ | input) | _) <;> simp only [Candidate] at h h'
  exact lanes4_injective (Lanes4.bytes_injective (Vector.toList_inj.mp (h.2.symm.trans h'.2)))

/-- With distinct seeds, a hit has one term. -/
theorem hitAt_unique {seeds : C.Term → Seed} (hseeds : Function.Injective seeds) {corrupt : Finset C.Party}
    {T₁ T₂ : C.Term} {t : (DistinguisherSpec C).Domain} (h₁ : HitAt seeds corrupt T₁ t)
    (h₂ : HitAt seeds corrupt T₂ t) : T₁ = T₂ := by
  rcases t with ((_ | input) | _) <;> simp only [HitAt] at h₁ h₂
  exact hseeds (Lanes4.bytes_injective (Vector.toList_inj.mp (h₁.2.2.symm.trans h₂.2.2)))

/-- A hit of `T` with the seed value `s` is a candidate for `s`. -/
theorem candidate_of_hitAt {master : MasterKey C} {T : C.Term} {s : BitVec 256} {corrupt : Finset C.Party}
    {t : (DistinguisherSpec C).Domain} (h : HitAt (master.withSeed T s).seeds corrupt T t) : Candidate s t := by
  rcases t with ((_ | input) | _) <;> simp only [HitAt] at h
  simpa [Candidate, MasterKey.withSeed] using And.intro h.1 h.2.2

/-- A hit of another term does not read the seed of `T`. -/
theorem hitAt_withSeed_ne (master : MasterKey C) {T T' : C.Term} (hT : T' ≠ T) (s s' : BitVec 256)
    (corrupt : Finset C.Party) (t : (DistinguisherSpec C).Domain) :
    HitAt (master.withSeed T s).seeds corrupt T' t ↔ HitAt (master.withSeed T s').seeds corrupt T' t := by
  rcases t with ((_ | input) | _) <;> simp [HitAt, MasterKey.withSeed, Function.update_of_ne hT]

/-- A tagged input that is no candidate for `s` and `s'` has one term slot for the two seed
values. -/
theorem slotOf_withSeed (master : MasterKey C) (T : C.Term) {s s' : BitVec 256} {input : HashInput}
    (h : keyBytes input ≠ (Tsig.lanes4 s).bytes.toList) (h' : keyBytes input ≠ (Tsig.lanes4 s').bytes.toList) :
    slotOf (master.withSeed T s).seeds input = slotOf (master.withSeed T s').seeds input := by
  have key : ∀ slot : C.Term × Point,
      (listEquivByteArray.symm (prfInput ((master.withSeed T s).seeds slot.1) slot.2) = input) =
        (listEquivByteArray.symm (prfInput ((master.withSeed T s').seeds slot.1) slot.2) = input) := by
    rintro ⟨T'', x⟩
    by_cases hT : T'' = T
    · subst hT
      simp only [MasterKey.withSeed, Function.update_self]
      exact propext ⟨fun e => (h (e ▸ Layout.prf_key _ x)).elim, fun e => (h' (e ▸ Layout.prf_key _ x)).elim⟩
    · simp [MasterKey.withSeed, Function.update_of_ne hT]
  unfold slotOf
  simp only [key]

/-! ## The hash calls of a share -/

theorem read_some {input : HashInput} {st : EagerState C} {slot : C.Term × Point}
    (h : slotOf st.master.seeds input = some slot) : ((eagerW C).read input).run st = pure (st.slots slot, st) := by
  simp only [StateT.run_mk, h]

theorem read_none {input : HashInput} {st : EagerState C} (h : slotOf st.master.seeds input = none) :
    ((eagerW C).read input).run st = (fun r => (r.1, { st with table := r.2 })) <$> sampleAt st.table input := by
  simp only [StateT.run_mk, h]

theorem run_map_map {σ α β γ : Type} (f : β → γ) (g : α → β) (x : StateT σ RomComp α) (s : σ) :
    (f <$> g <$> x).run s = (fun p => (f (g p.1), p.2)) <$> x.run s := by
  simp [Functor.map_map]

theorem map_map_eq {α β γ δ ε : Type} (x : RomComp α) (f : β → γ) (g : α → β) (h : ε → γ) (f' : δ → ε) (g' : α → δ)
    (hfg : ∀ a, f (g a) = h (f' (g' a))) : f <$> g <$> x = h <$> f' <$> g' <$> x := by
  simp only [Functor.map_map]
  exact congrArg (· <$> x) (funext hfg)

theorem hash_prf_run (seed : Seed) (x : Point) (st : EagerState C) :
    ((eagerW C).hash.prf seed x).run st = (fun p => (Lanes2.read ⟨(digestEquiv p.1).toArray⟩ 0, p.2)) <$>
      ((eagerW C).read (listEquivByteArray.symm (prfInput seed x))).run st :=
  run_map_map _ _ _ _

theorem hash_mask_run (key : Seed) (x : Point) (message : Message) (J : C.Quorum) (st : EagerState C) :
    ((eagerW C).hash.mask key x message J).run st = (fun p => (Lanes2.read ⟨(digestEquiv p.1).toArray⟩ 0, p.2)) <$>
      ((eagerW C).read (listEquivByteArray.symm (maskInput key x message J))).run st :=
  run_map_map _ _ _ _

/-- With distinct seeds, a PRF call of a share reads the term slot. -/
theorem prf_run (layout : Layout) (st : EagerState C) (hseeds : Function.Injective st.master.seeds)
    (T : C.Term) (x : Point) :
    ((eagerW C).hash.prf (st.master.seeds T) x).run st =
      pure (Lanes2.read ⟨(digestEquiv (st.slots (T, x))).toArray⟩ 0, st) := by
  rw [hash_prf_run, read_some (Layout.slotOf_eq layout hseeds T x)]
  rfl

/-- A mask call does not read the master key. -/
theorem mask_stateMap (M : MasterKey C) (key : Seed) (x : Point) (message : Message) (J : C.Quorum) :
    StateMap (fun e : EagerState C => { e with master := M }) ((eagerW C).hash.mask key x message J)
      ((eagerW C).hash.mask key x message J) := by
  intro e
  rw [hash_mask_run, hash_mask_run, read_none (slotOf_mask _ _ _ _ _), read_none (slotOf_mask _ _ _ _ _)]
  exact map_map_eq _ _ _ _ _ _ fun _ => rfl

/-- A first step with a fixed value and a second step through a map of the state. -/
theorem run_bind_stateMap {m : Type → Type} [Monad m] [LawfulMonad m] {σ α β : Type} {φ : σ → σ}
    {m₁ m₂ : StateT σ m α} {k : α → StateT σ m β} {s : σ} {a : α} (h₁ : m₁.run (φ s) = pure (a, φ s))
    (h₂ : m₂.run s = pure (a, s)) (hk : StateMap φ (k a) (k a)) :
    (m₁ >>= k).run (φ s) = Prod.map id φ <$> (m₂ >>= k).run s := by
  rw [StateT.run_bind, StateT.run_bind, h₁, h₂, pure_bind, pure_bind]
  exact hk s

/-- A run of a list of steps that each give a fixed value and keep the state. -/
theorem mapM_run_const {σ β γ : Type} (f : γ → StateT σ RomComp β) (g : γ → β) (s : σ) :
    ∀ l : List γ, (∀ a ∈ l, (f a).run s = pure (g a, s)) → (l.mapM f).run s = pure (l.map g, s)
  | [] => fun _ => by simp
  | a :: l => fun h => by
    simp [List.mapM_cons, StateT.run_bind, h a List.mem_cons_self,
      mapM_run_const f g s l fun b hb => h b (List.mem_cons_of_mem a hb)]

/-- The seed of a held term in the keys of an operator. -/
theorem keys_seed (M : MasterKey C) {i : C.Party} {T : C.Term} (h : i ∉ T.1) : (M.keys i).seed T = M.seeds T := by
  simp [MasterKey.keys, Committee.holders, h]

/-- A share reads the term slot of `T` by its slot, so it does not read the bytes of a seed.

Two master keys with distinct seeds and one set of pair keys give one share from one table of
slots. -/
theorem evalShare_reseed (layout : Layout) (st : EagerState C) (M M' : MasterKey C)
    (hM : Function.Injective M.seeds) (hM' : Function.Injective M'.seeds) (hpair : M.pairKeys = M'.pairKeys)
    (i : C.Party) (J : C.Quorum) (x : Point) (ec : Message) :
    (evalShare (eagerW C).hash (M.keys i) i J x ec).run { st with master := M } =
      Prod.map id (fun e : EagerState C => { e with master := M }) <$>
        (evalShare (eagerW C).hash (M'.keys i) i J x ec).run { st with master := M' } := by
  let value : C.Term → Digest := fun T => Lanes2.read ⟨(digestEquiv (st.slots (T, x))).toArray⟩ 0
  have hterms : ∀ (N : MasterKey C), Function.Injective N.seeds →
      ((C.terms.filter (· ∈ Tsig.L J i)).mapM fun T =>
        (eagerW C).hash.prf (((N.keys i).withParam ⟨0, 0⟩).seed T) x).run { st with master := N } =
        pure ((C.terms.filter (· ∈ Tsig.L J i)).map value, { st with master := N }) := fun N hN =>
    mapM_run_const _ value _ _ fun T hT => by
      have hL : T ∈ Tsig.L J i := by simpa using (List.mem_filter.mp hT).2
      have h := prf_run layout { st with master := N } hN T x
      simp only [OperatorKeys.withParam, keys_seed N (not_mem_of_mem_L hL)]
      exact h
  have hkeys : ((M.keys i).withParam ⟨0, 0⟩).pairKey = ((M'.keys i).withParam ⟨0, 0⟩).pairKey := by
    simp [OperatorKeys.withParam, MasterKey.keys, hpair]
  have hk := (StateMap.mapM (fun j => mask_stateMap M (((M'.keys i).withParam ⟨0, 0⟩).pairKey j) x ec J)
    (C.parties.filter fun j => j ∈ J.1 ∧ j ≠ i)).bind fun masks =>
      StateMap.pure (m := RomComp) (φ := fun e : EagerState C => { e with master := M })
        (((C.terms.filter (· ∈ Tsig.L J i)).map value ++ masks).foldl Tsig.xor ⟨0, 0⟩)
  simp only [evalShare, Tsig.eval, hkeys]
  exact run_bind_stateMap (s := { st with master := M' })
    (k := fun terms => (C.parties.filter fun j => j ∈ J.1 ∧ j ≠ i).mapM
      (fun j => (eagerW C).hash.mask (((M'.keys i).withParam ⟨0, 0⟩).pairKey j) x ec J) >>= fun masks =>
        pure ((terms ++ masks).foldl Tsig.xor ⟨0, 0⟩)) (hterms M hM) (hterms M' hM') hk

/-! ## One step for two seed values -/

/-- The state of the eager world with the master key `master₀` and the seed value `s` at `T`. -/
abbrev reseedState (T : C.Term) (master₀ : MasterKey C) (s : BitVec 256) (st : EagerState C × Log C) :
    EagerState C × Log C :=
  ({ st.1 with master := master₀.withSeed T s }, st.2)

/-- The world of `eagerW`, as a reducible structure. It is `(eagerWorld C false).world` by `rfl`. -/
abbrev eagerWW (C : Committee) : World C where
  State := EagerState C × Log C
  init := (eagerWorld C false).world.init
  step := (eagerW C).step
  seeds st := st.1.master.seeds
  corrupt st := st.2.corrupt

/-- An accepted corruption of an operator that holds `T`. -/
def Reveals (T : C.Term) (log : Log C) : (DistinguisherSpec C).Domain → Prop
  | .inr (.corrupt i) => (log.step true (.corrupt i)).isSome ∧ i ∉ T.1
  | _ => False

/-- An operator in `T` has the zero seed at `T`, so its keys do not read the seed of `T`. -/
theorem keys_withSeed (master₀ : MasterKey C) {T : C.Term} {i : C.Party} (hi : i ∈ T.1) (s s' : BitVec 256) :
    (master₀.withSeed T s).keys i = (master₀.withSeed T s').keys i := by
  simp only [MasterKey.keys, MasterKey.withSeed, OperatorKeys.mk.injEq, and_true]
  funext T''
  by_cases hT : T'' = T
  · subst hT
    simp [Committee.holders, hi]
  · simp [Function.update_of_ne hT]

/-- One step of the eager world for two seed values. -/
theorem step_reseed (layout : Layout) (T : C.Term) (master₀ : MasterKey C) {s s' : BitVec 256}
    (hs : Function.Injective (master₀.withSeed T s).seeds) (hs' : Function.Injective (master₀.withSeed T s').seeds)
    (st : EagerState C × Log C) (t : (DistinguisherSpec C).Domain) (hc : ¬Candidate s t) (hc' : ¬Candidate s' t)
    (hrev : ¬Reveals T st.2 t) :
    (eagerW C).step (reseedState T master₀ s st) t =
      Prod.map id (reseedState T master₀ s) <$> (eagerW C).step (reseedState T master₀ s' st) t := by
  obtain ⟨es, log⟩ := st
  rcases t with ((n | input) | (i | ⟨i, J, x, ec⟩ | x))
  · simp [TableWorld.step, reseedState, Functor.map_map, Prod.map]
  · by_cases htag : Tagged input
    · have hk : keyBytes input ≠ (Tsig.lanes4 s).bytes.toList := fun h => hc ⟨htag, h⟩
      have hk' : keyBytes input ≠ (Tsig.lanes4 s').bytes.toList := fun h => hc' ⟨htag, h⟩
      simp only [TableWorld.step, htag, ↓reduceIte, StateT.run_mk, slotOf_withSeed master₀ T hk hk']
      cases slotOf (master₀.withSeed T s').seeds input <;> simp [Functor.map_map, reseedState, Prod.map]
    · simp [TableWorld.step, htag, reseedState, Functor.map_map, Prod.map]
  · simp only [Reveals, not_and, not_not] at hrev
    simp only [TableWorld.step, reseedState]
    cases hlog : log.step true (.corrupt i) with
    | none =>
      simp [reseedState, Prod.map]
      rfl
    | some next =>
      have hi := hrev (by simp [hlog])
      simp [keys_withSeed master₀ hi s s', reseedState, Prod.map]
      rfl
  · simp only [TableWorld.step, reseedState]
    cases hlog : log.step true (.eval i J x ec) with
    | none =>
      simp [reseedState, Prod.map]
      rfl
    | some next =>
      have h := evalShare_reseed layout es (master₀.withSeed T s) (master₀.withSeed T s') hs hs' rfl i J x ec
      simp only [StateT.run_pure, pure_bind] at h ⊢
      rw [h]
      simp [Functor.map_map, reseedState, Prod.map]
      rfl
  · simp [TableWorld.step, reseedState, Prod.map]
    rfl

/-- One stopped step serves the two seed values `s` and `s'`, up to the seed in the state.

The query is no candidate for `s` or for `s'`, and it does not reveal `T`. -/
theorem stoppedStep_reseed (layout : Layout) (T : C.Term) (master₀ : MasterKey C) {s s' : BitVec 256}
    (hs : Function.Injective (master₀.withSeed T s).seeds) (hs' : Function.Injective (master₀.withSeed T s').seeds)
    (st : EagerState C × Log C) (t : (DistinguisherSpec C).Domain) (hc : ¬Candidate s t) (hc' : ¬Candidate s' t)
    (hrev : ¬Reveals T st.2 t) :
    (eagerWW C).stoppedStep (reseedState T master₀ s st, none) t =
      Prod.map id (Prod.map (reseedState T master₀ s) id) <$>
        (eagerWW C).stoppedStep (reseedState T master₀ s' st, none) t := by
  have hiff : ∀ T', HitAt (master₀.withSeed T s).seeds st.2.corrupt T' t ↔
      HitAt (master₀.withSeed T s').seeds st.2.corrupt T' t := fun T' => by
    by_cases hT : T' = T
    · subst hT
      exact ⟨fun h => (hc (candidate_of_hitAt h)).elim, fun h => (hc' (candidate_of_hitAt h)).elim⟩
    · exact hitAt_withSeed_ne master₀ hT s s' _ t
  simp only [World.stoppedStep, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  by_cases hex : ∃ T', HitAt (master₀.withSeed T s).seeds st.2.corrupt T' t
  · obtain ⟨T₀, h₀⟩ := hex
    have h₀' := (hiff T₀).mp h₀
    have key : ∀ h : ∃ T', HitAt (master₀.withSeed T s).seeds st.2.corrupt T' t, h.choose = T₀ :=
      fun h => hitAt_unique hs h.choose_spec h₀
    have key' : ∀ h : ∃ T', HitAt (master₀.withSeed T s').seeds st.2.corrupt T' t, h.choose = T₀ :=
      fun h => hitAt_unique hs' h.choose_spec h₀'
    rw [dite_eq_left_of_eq_true (eq_true ⟨T₀, h₀⟩), dite_eq_left_of_eq_true (eq_true ⟨T₀, h₀'⟩)]
    simp [key, key', reseedState, Prod.map, id_eq]
  · have hex' : ¬∃ T', HitAt (master₀.withSeed T s').seeds st.2.corrupt T' t :=
      fun h => hex (h.imp fun T' h => (hiff T').mpr h)
    rw [dite_eq_right_of_eq_false (eq_false hex), dite_eq_right_of_eq_false (eq_false hex')]
    have h := step_reseed layout T master₀ hs hs' st t hc hc' hrev
    erw [h]
    simp [Functor.map_map, reseedState, Prod.map, id_eq]

end ThresholdLeanXmss.Tprf.Charge
