module

public import ThresholdLeanXmssDkg.Proofs.Mpc.HonestExecution.CompleteCoin

/-!
# The law of a coin from fresh streams

The potential of an event of a finite set `S` of stream cells is its probability when the cells of
`S` that are not cached take uniform values.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

section Potential

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [sampleRange : ∀ t, SampleableType (hs.Range t)]
  {C : Committee} (S : Finset (StreamInput C)) (Ev : (StreamInput C → Bit) → Prop)

instance fillSampleable : SampleableType (S → Bit) := SampleableType.piOfFintype _

/-- The cells of `S` with a cached value keep it, and each other cell of `S` takes the value of
`u`. -/
def fillCells (cache : (StreamInput C →ₒ Bit).QueryCache) (u : S → Bit) : StreamInput C → Bit :=
  fun x => match cache x with
    | some b => b
    | none => if h : x ∈ S then u ⟨x, h⟩ else 0

/-- The uncached cells of `S` with uniform values. -/
def fillOf (w : World hs C) : ProbComp (StreamInput C → Bit) :=
  (fillCells S w.2) <$> ($ᵗ (S → Bit))

/-- **Event potential**. This is the probability of the event when independent uniform values
fill the uncached cells of the designated set. -/
def potential (w : World hs C) : ℝ≥0∞ := Pr{let f ← fillOf S w}[Ev f]

/-- The computation `m` keeps the potential in expectation. -/
def KeepsPotential {α : Type} (m : StateT (World hs C) ProbComp α) : Prop :=
  ∀ w, Pr{let f ← m.run w >>= fun z => fillOf S z.2}[Ev f] ≤ potential S Ev w

variable {S Ev}

omit [DecidableEq ι] in
private theorem keepsPotential_pure
    {ι : Type} {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)] {C : Committee}
    {S : Finset (StreamInput C)} {Ev : (StreamInput C → Bit) → Prop} {α : Type} (a : α) :
    KeepsPotential (hs := hs) S Ev (pure a : StateT (World hs C) ProbComp α) := by
  intro w
  simp [potential]

omit [DecidableEq ι] in
private theorem keepsPotential_bind
    {ι : Type} {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)] {C : Committee}
    {S : Finset (StreamInput C)} {Ev : (StreamInput C → Bit) → Prop} {α β : Type} {m : StateT (World hs C) ProbComp α}
    {f : α → StateT (World hs C) ProbComp β} (hm : KeepsPotential S Ev m)
    (hf : ∀ a, KeepsPotential S Ev (f a)) : KeepsPotential S Ev (m >>= f) := by
  intro w
  have step : (m >>= f).run w >>= (fun z => fillOf S z.2) =
      m.run w >>= fun p => (f p.1).run p.2 >>= fun z => fillOf S z.2 := by
    rw [StateT.run_bind, bind_assoc]
  rw [step]
  exact le_trans (prEvent_bind_mono_of_forall_le_of_support (m.run w)
    (fun p => (f p.1).run p.2 >>= fun z => fillOf S z.2) (fun z => fillOf S z.2) Ev Ev
    fun p _ => hf p.1 p.2) (hm w)

omit [DecidableEq ι] in
private theorem keepsPotential_sequenceFin {α : Type} :
    ∀ {n : ℕ} (X : Fin n → StateT (World hs C) ProbComp α), (∀ i, KeepsPotential S Ev (X i)) →
      KeepsPotential S Ev (OverPermutation.sequenceFin X)
  | 0, X, _ => keepsPotential_pure _
  | n + 1, X, hX => by
    unfold OverPermutation.sequenceFin
    exact keepsPotential_bind (hX 0) fun _ =>
      keepsPotential_bind (keepsPotential_sequenceFin _ fun i => hX i.succ) fun _ =>
        keepsPotential_pure _

omit [DecidableEq ι] in
/-- A computation whose calls keep the potential keeps it. -/
private theorem keepsPotential_simulateQ {κ : Type} {spec : OracleSpec κ}
    (impl : QueryImpl spec (StateT (World hs C) ProbComp))
    (h : ∀ q, KeepsPotential S Ev (impl q)) {α : Type} (oa : OracleComp spec α) :
    KeepsPotential S Ev (simulateQ impl oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    rw [simulateQ_pure]
    exact keepsPotential_pure a
  | query_bind q k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map]
    exact keepsPotential_bind (h q) ih

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem fillCells_cacheQuery_mem (cache : (StreamInput C →ₒ Bit).QueryCache) (x : StreamInput C)
    (hc : cache x = none) (hx : x ∈ S) (v : Bit) (u : S → Bit) :
    fillCells S (cache.cacheQuery x v) u = fillCells S cache (Function.update u ⟨x, hx⟩ v) := by
  funext y
  by_cases hy : y = x
  · subst y
    simp [fillCells, hc, hx]
  · cases hcy : cache y with
    | some b => simp [fillCells, QueryCache.cacheQuery_of_ne _ _ hy, hcy]
    | none =>
      by_cases hyS : y ∈ S
      · have hne : (⟨y, hyS⟩ : S) ≠ ⟨x, hx⟩ := fun h => hy (congrArg Subtype.val h)
        simp [fillCells, QueryCache.cacheQuery_of_ne _ _ hy, hcy, hyS, Function.update_of_ne hne]
      · simp [fillCells, QueryCache.cacheQuery_of_ne _ _ hy, hcy, hyS]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem fillCells_cacheQuery_not_mem (cache : (StreamInput C →ₒ Bit).QueryCache)
    (x : StreamInput C) (hx : x ∉ S) (v : Bit) (u : S → Bit) :
    ∀ y ∈ S, fillCells S (cache.cacheQuery x v) u y = fillCells S cache u y := by
  intro y hy
  have hne : y ≠ x := fun h => hx (h ▸ hy)
  simp only [fillCells, QueryCache.cacheQuery_of_ne _ _ hne]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A uniform table with one cell patched by a fresh uniform value is uniform. -/
private theorem prEvent_update_uniform (i : S) (Q : (S → Bit) → Prop) :
    Pr{let v ← $ᵗ Bit; let u ← $ᵗ (S → Bit)}[Q (Function.update u i v)] =
      Pr{let u ← $ᵗ (S → Bit)}[Q u] := by
  let : MeasurableSpace Bit := ⊤
  have patch := evalDist_uniformSample_patchList (D := S) (R := Bit) [i]
  have swap := OracleComp.evalDist_bind_bind_swap ($ᵗ Bit) ($ᵗ (S → Bit))
    fun v u => (pure (Function.update u i v) : ProbComp (S → Bit))
  have e : 𝒟[$ᵗ Bit >>= fun v => $ᵗ (S → Bit) >>= fun u =>
      (pure (Function.update u i v) : ProbComp (S → Bit))] = 𝒟[$ᵗ (S → Bit)] := by
    simp only [patchTable, pure_bind] at patch
    rw [swap]
    exact patch
  have h := (EvalDistEq.of_evalDist_eq e).prEvent_eq Q
  simpa [← bind_pure_comp] using h

/-- Each call of the world keeps the potential of an event of the cells of `S`. -/
private theorem keepsPotential_worldImpl (local_ : ∀ f g, (∀ x ∈ S, f x = g x) → Ev f → Ev g)
    (t : (unifSpec + StreamWorld hs C).Domain) :
    KeepsPotential S Ev (worldImpl (hs := hs) (C := C) t) := by
  intro w
  rcases t with n | x | x
  · show Pr{let f ← (StateT.lift (liftM (OracleSpec.query (spec := unifSpec) n)) :
      StateT (World hs C) ProbComp _).run w >>= fun z => fillOf S z.2}[Ev f] ≤ _
    rw [StateT.run_lift, bind_assoc]
    refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun r _ => ?_
    rw [pure_bind]
    exact le_rfl
  · have e : (worldImpl (C := C) (.inr (.inl x))).run w =
        (fun r => (r.1, (r.2, w.2))) <$> (hs.randomOracle x).run w.1 := rfl
    rw [e, bind_map_left]
    exact prEvent_bind_le_of_forall_le_of_support _ _ _ fun r _ => le_rfl
  · have e : (worldImpl (hs := hs) (.inr (.inr x))).run w =
        (fun r => (r.1, (w.1, r.2))) <$> ((StreamInput C →ₒ Bit).randomOracle x).run w.2 := rfl
    rw [e, bind_map_left]
    cases hc : w.2 x with
    | some v =>
      rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_some _ hc, pure_bind]
      exact le_rfl
    | none =>
      rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ hc, bind_map_left]
      by_cases hx : x ∈ S
      · have h := prEvent_update_uniform (S := S) ⟨x, hx⟩ fun u => Ev (fillCells S w.2 u)
        simp only [fillOf, potential, prEvent_map] at h ⊢
        refine le_of_eq (Eq.trans ?_ h)
        simp only [uniformSampleImpl, fillCells_cacheQuery_mem w.2 x hc hx, ← bind_pure_comp,
          bind_assoc, pure_bind]
      · refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun v _ => ?_
        simp only [fillOf, potential, prEvent_map]
        exact prEvent_mono _ _ _ fun u h =>
          local_ _ _ (fillCells_cacheQuery_not_mem w.2 x hx v u) h

variable {E : Type}

/-- A computation of the world keeps the potential. -/
private theorem keepsPotential_simulateQ_worldImpl (local_ : ∀ f g, (∀ x ∈ S, f x = g x) → Ev f → Ev g)
    {α : Type} (oa : OracleComp (unifSpec + StreamWorld hs C) α) :
    KeepsPotential S Ev (simulateQ worldImpl oa) :=
  keepsPotential_simulateQ worldImpl (keepsPotential_worldImpl local_) oa

private theorem keepsPotential_executeRounds (local_ : ∀ f g, (∀ x ∈ S, f x = g x) → Ev f → Ev g)
    (D : Coalition C) (net : NetAdversary (StreamWorld hs C) C E) {κ : Type} {G : OracleSpec κ}
    {α : Type} : ∀ (fuel : ℕ) (state : net.State)
      (steps : C.Party → Step (StreamWorld hs C) C E G α),
      KeepsPotential S Ev (executeRounds worldRoles D net fuel state steps)
  | 0, _, _ => keepsPotential_pure _
  | fuel + 1, state, steps => by
    unfold executeRounds
    split_ifs
    · exact keepsPotential_pure _
    · refine keepsPotential_bind ?_ fun p => ?_
      · unfold stepRound
        refine keepsPotential_bind (keepsPotential_simulateQ_worldImpl local_ _) fun y => ?_
        obtain ⟨st, sent⟩ := y
        refine keepsPotential_bind (keepsPotential_sequenceFin _ fun j => ?_) fun _ =>
          keepsPotential_pure _
        split
        · exact keepsPotential_pure _
        · split_ifs
          · exact keepsPotential_pure _
          · exact keepsPotential_simulateQ_worldImpl local_ _
        · exact keepsPotential_pure _
      · obtain ⟨st, sts, _⟩ := p
        exact keepsPotential_executeRounds local_ D net fuel st sts

/-- A network phase preserves the probability of an event that depends only on the designated
cells, averaged over their missing values. -/
theorem keepsPotential_executePhase (local_ : ∀ f g, (∀ x ∈ S, f x = g x) → Ev f → Ev g)
    (D : Coalition C) (net : NetAdversary (StreamWorld hs C) C E) {κ : Type} {G : OracleSpec κ}
    {α : Type} (fuel : ℕ) (state : net.State) (program : C.Party → PartyM (StreamWorld hs C) C E G α) :
    KeepsPotential S Ev (executePhase worldRoles D net fuel state program) := by
  unfold executePhase startSteps
  refine keepsPotential_bind (keepsPotential_sequenceFin _ fun i => ?_) fun s =>
    keepsPotential_executeRounds local_ D net fuel state s
  split_ifs
  · exact keepsPotential_pure _
  · exact keepsPotential_simulateQ_worldImpl local_ _

omit [DecidableEq ι] in
/-- At the end of a computation that keeps the potential, the event `Ev` of the cached cells of
`S` has at most the potential of the start. -/
theorem prEvent_cached_le_potential
    {ι : Type} {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)] {C : Committee}
    {S : Finset (StreamInput C)} {Ev : (StreamInput C → Bit) → Prop} {α : Type} {m : StateT (World hs C) ProbComp α}
    (hm : KeepsPotential S Ev m) (local_ : ∀ f g, (∀ x ∈ S, f x = g x) → Ev f → Ev g)
    (w : World hs C) :
    Pr{let z ← m.run w}[(∀ x ∈ S, (z.2.2 x).isSome) ∧ Ev (fun x => (z.2.2 x).getD 0)] ≤
      potential S Ev w := by
  refine le_trans ?_ (hm w)
  conv_lhs => rw [← bind_pure (m.run w)]
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun z _ => ?_
  by_cases hA : (∀ x ∈ S, (z.2.2 x).isSome) ∧ Ev (fun x => (z.2.2 x).getD 0)
  · have all : ∀ u, Ev (fillCells S z.2.2 u) := fun u => local_ _ _ (fun x hx => by
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hA.1 x hx)
      simp [fillCells, hb]) hA.2
    have one : Pr{let f ← fillOf S z.2}[Ev f] = 1 := by
      rw [fillOf, prEvent_map, SampleableType.prEvent_uniformSample,
        Finset.filter_true_of_mem fun u _ => all u, Finset.card_univ]
      exact ENNReal.div_self (by simp) (by simp)
    rw [one, prEvent_pure, ite_eq_left hA]
  · rw [prEvent_pure, ite_eq_right hA]
    exact bot_le

/-- In a phase from the cut `c`, the event `Ev` of the cached cells of `S` at the end has at most
the potential of the world of `c`. -/
private theorem prEvent_cutPhase_le_potential (local_ : ∀ f g, (∀ x ∈ S, f x = g x) → Ev f → Ev g)
    {ρ ρ' : Type} (D : Coalition C) (net : NetAdversary (StreamWorld hs C) C E) (k : ℕ)
    (prog : ρ → PartyM (StreamWorld hs C) C E RealSpec ρ')
    (c : (net.State × (C.Party → Option ρ)) × World hs C) :
    Pr{let z ← cutPhase D net k prog c}[(∀ x ∈ S, (z.2.2 x).isSome) ∧
      Ev (fun x => (z.2.2 x).getD 0)] ≤ potential S Ev c.2 :=
  prEvent_cached_le_potential (keepsPotential_executePhase local_ D net k c.1.1 _) local_ c.2

end Potential

section Cells

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [sampleRange : ∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E : Type} [Field E] [Algebra Bit E] (real : Hash C (OracleComp (unifSpec + hs)))
  (K : Constants C E)

/-- A settled call of the stream oracle reads its cached cell. -/
private theorem settled_streamQuery {x : StreamInput C} {w : World hs C} {b : Bit}
    (h : Settled w (liftM (OracleSpec.query (spec := unifSpec + StreamWorld hs C) (.inr (.inr x))))
      b) : w.2 x = some b := by
  unfold Settled at h
  have e : (simulateQ worldImpl (liftM (OracleSpec.query (spec := unifSpec + StreamWorld hs C)
      (.inr (.inr x))))).run w =
      (fun r => (r.1, (w.1, r.2))) <$> ((StreamInput C →ₒ Bit).randomOracle x).run w.2 := by
    simp only [simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query, id_map]
    rfl
  rw [e] at h
  cases hc : w.2 x with
  | none =>
    rw [QueryImpl.withCaching_run_none _ hc, map_eq_bind_pure_comp,
      map_eq_bind_pure_comp] at h
    obtain ⟨r, hr, hp⟩ := (bind_eq_pure_iff _ _ _).1 h
    obtain ⟨u, _, hu⟩ := (bind_eq_pure_iff _ _ _).1 hr
    obtain rfl : (u, w.2.cacheQuery x u) = r := (pure_inj _ _).1 hu
    have e2 := (pure_inj _ _).1 hp
    have same : w.2.cacheQuery x u = w.2 := congrArg (fun z => z.2.2) e2
    rw [← same, QueryCache.cacheQuery_self] at hc
    cases hc
  | some v =>
    rw [QueryImpl.withCaching_run_some _ hc, map_pure] at h
    have e2 := (pure_inj _ _).1 h
    rw [show v = b from congrArg Prod.fst e2]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
private theorem hiddenStream_term (T : C.Term) (key : Seed) (ρ idx position : ℕ) :
    (hiddenHash real noCoalition).stream (.term T) key ρ idx position =
      liftM (OracleSpec.query (spec := unifSpec + StreamWorld hs C)
        (.inr (.inr ((.term T, key), ρ, idx, position)))) := by
  have hidden : Hidden (noCoalition (C := C)) (.term T) := by simp [Hidden, KnownTo, noCoalition]
  simp only [hiddenHash, ite_eq_left hidden]
  rfl

/-- A settled draw of elements of a term reads the cached cells of its stream. -/
theorem settled_termDraw {T : C.Term} {key : Seed} {ρ idx count : ℕ} {w : World hs C}
    {r : ℕ → E}
    (h : Settled w ((elementCodec (hiddenHash real noCoalition) K).draw (.term T) key ρ idx count)
      r) :
    (∀ position < elementBits * count, (w.2 ((.term T, key), ρ, idx, position)).isSome) ∧
      ∀ g < count, r g =
        K.encode.symm fun j => (w.2 ((.term T, key), ρ, idx, elementBits * g + j)).getD 0 := by
  simp only [elementCodec, prgBits, bind_assoc, pure_bind] at h
  obtain ⟨bits, hbits, hrest⟩ := Settled.bind_inv h
  obtain rfl := Settled.unique hrest (Settled.of_pure _ _)
  obtain ⟨each, hb⟩ := Settled.mapM_inv (0 : Bit) (List.range (elementBits * count)) hbits
  have cell : ∀ position < elementBits * count, w.2 ((.term T, key), ρ, idx, position) =
      some (settledValue w ((hiddenHash real noCoalition).stream (.term T) key ρ idx position) 0) :=
    fun position hp => settled_streamQuery (by
      rw [← hiddenStream_term real]
      exact each position (List.mem_range.2 hp))
  refine ⟨fun position hp => by rw [cell position hp]; rfl, fun g hg => ?_⟩
  beta_reduce
  congr 1
  funext j
  have bound : elementBits * g + j < elementBits * count := by
    have := j.isLt
    have : elementBits * (g + 1) ≤ elementBits * count := Nat.mul_le_mul_left _ hg
    rw [Nat.mul_succ] at this
    omega
  rw [hb, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range bound,
    Option.map_some, Option.getD_some, cell _ bound, Option.getD_some]

end Cells

/-- At most one value of a block of `k` coordinates completes the other coordinates to a solution
of `Q`. So a uniform table solves `Q` with probability at most `1 / 2^k`. -/
private theorem prEvent_block_le {S : Type} [Fintype S] [DecidableEq S] [SampleableType (S → Bit)]
    {k : ℕ} (ι : Fin k → S) (hι : Function.Injective ι) (Q : (S → Bit) → Prop)
    (hQ : ∀ u u', (∀ s, (∀ j, ι j ≠ s) → u s = u' s) → Q u → Q u' → ∀ j, u (ι j) = u' (ι j)) :
    Pr{let u ← $ᵗ (S → Bit)}[Q u] ≤ 1 / 2 ^ k := by
  rw [SampleableType.prEvent_uniformSample]
  set A := Finset.univ.filter Q
  let f : (S → Bit) × (Fin k → Bit) → (S → Bit) := fun p s =>
    if h : ∃ j, ι j = s then p.2 h.choose else p.1 s
  have key : A.card * 2 ^ k ≤ Fintype.card (S → Bit) := by
    have hcard : (A ×ˢ (Finset.univ : Finset (Fin k → Bit))).card = A.card * 2 ^ k := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    rw [← hcard, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
    intro p hp q hq hpq
    have hpq' : ∀ s, f p s = f q s := fun s => congrFun hpq s
    have two : ∀ j, p.2 j = q.2 j := fun j => by
      have h := hpq' (ι j)
      have ex : ∃ j', ι j' = ι j := ⟨j, rfl⟩
      simp only [f, dite_eq_left ex] at h
      have hc : ex.choose = j := hι ex.choose_spec
      rwa [hc] at h
    have off : ∀ s, (∀ j, ι j ≠ s) → p.1 s = q.1 s := fun s hs => by
      have h := hpq' s
      have nex : ¬ ∃ j, ι j = s := fun ⟨j, hj⟩ => hs j hj
      simpa only [f, dite_eq_right nex] using h
    have hp1 : Q p.1 := (Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_coe.1 hp)).1).2
    have hq1 : Q q.1 := (Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_coe.1 hq)).1).2
    have on := hQ p.1 q.1 off hp1 hq1
    refine Prod.ext (funext fun s => ?_) (funext two)
    by_cases hs : ∃ j, ι j = s
    · obtain ⟨j, rfl⟩ := hs
      exact on j
    · exact off s fun j hj => hs ⟨j, hj⟩
  apply ENNReal.div_le_of_le_mul
  rw [one_div, ← ENNReal.div_eq_inv_mul]
  refine (ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness))).2 ?_
  exact_mod_cast key

section FirstCoin

variable {C : Committee} {E : Type} [Field E] [Algebra Bit E] (K : Constants C E)

/-- The stream cell that supplies bit `j` of coin element `g` for term `T` at label `ρ`. -/
def coinCell (seeds : C.Term → Seed) (ρ : ℕ) (T : C.Term) (g : ℕ) (j : Fin elementBits) :
    StreamInput C :=
  ((.term T, seeds T), ρ, 1, elementBits * g + j)

/-- Coin element `g` is the sum of the contributions from the terms. -/
def coinValue (seeds : C.Term → Seed) (ρ : ℕ) (f : StreamInput C → Bit) (g : ℕ) : E :=
  ∑ T, K.encode.symm fun j => f (coinCell seeds ρ T g j)

include K in
private theorem card_eq_elementBits [Fintype E] : Fintype.card E = 2 ^ elementBits := by
  rw [Fintype.card_congr K.encode, Fintype.card_fun, Fintype.card_fin, ZMod.card]

/-- A fresh term contributes a uniform field element to the coin. This bounds the probability of
a given sum by the reciprocal of the field size. -/
theorem prEvent_coinValue_le [Fintype E] (S : Finset (StreamInput C))
    (cache : (StreamInput C →ₒ Bit).QueryCache) (seeds : C.Term → Seed) (ρ g : ℕ) (a : E)
    (T₀ : C.Term)
    (mem : ∀ j, coinCell seeds ρ T₀ g j ∈ S) (fresh : ∀ j, cache (coinCell seeds ρ T₀ g j) = none) :
    Pr{let u ← $ᵗ (S → Bit)}[coinValue K seeds ρ (fillCells S cache u) g = a] ≤
      1 / Fintype.card E := by
  rw [card_eq_elementBits K, Nat.cast_pow, Nat.cast_ofNat]
  have at₀ : ∀ (u : S → Bit) j, fillCells S cache u (coinCell seeds ρ T₀ g j) = u ⟨_, mem j⟩ :=
    fun u j => by simp [fillCells, fresh j, mem j]
  refine prEvent_block_le (fun j => ⟨coinCell seeds ρ T₀ g j, mem j⟩) (fun j j' h => ?_) _ ?_
  · have h' := congrArg (fun x : S => x.1.2.2.2) h
    simp only [coinCell] at h'
    exact Fin.ext (by omega)
  · intro u u' off hu hu' j
    have rest : ∀ T ∈ Finset.univ.erase T₀,
        (K.encode.symm fun j => fillCells S cache u (coinCell seeds ρ T g j)) =
          K.encode.symm fun j => fillCells S cache u' (coinCell seeds ρ T g j) := by
      intro T hT
      have hne : T ≠ T₀ := Finset.ne_of_mem_erase hT
      congr 1
      funext j
      simp only [fillCells]
      split
      · rfl
      · split_ifs with hx
        · refine off _ fun j' hj' => hne ?_
          have h1 := congrArg (fun x : S => x.1.1.1) hj'
          simp only [coinCell, KeyName.term.injEq] at h1
          exact h1.symm
        · rfl
    have split : ∀ v : S → Bit, coinValue K seeds ρ (fillCells S cache v) g =
        (K.encode.symm fun j => fillCells S cache v (coinCell seeds ρ T₀ g j)) +
          ∑ T ∈ Finset.univ.erase T₀,
            K.encode.symm fun j => fillCells S cache v (coinCell seeds ρ T g j) := fun v => by
      rw [coinValue, ← Finset.add_sum_erase _ _ (Finset.mem_univ T₀)]
    rw [split, Finset.sum_congr rfl rest] at hu
    rw [split] at hu'
    have e := K.encode.symm.injective (add_right_cancel (hu.trans hu'.symm))
    have := congrFun e j
    rwa [at₀, at₀] at this

end FirstCoin

section FirstCoinBound

open ThresholdLeanXmss.Dkg

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [sampleRange : ∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E : Type} [Field E] [Algebra Bit E] (real : Hash C (OracleComp (unifSpec + hs)))
  (K : Constants C E) {P : Type}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- Every term has a holder. -/
theorem holders_nonempty (T : C.Term) : ∃ i, i ∈ C.holders T := by
  have pos : 0 < (C.holders T).card := by
    rw [Committee.holders, Finset.card_compl, Fintype.card_fin, T.2]
    have := C.one_le_t
    unfold Committee.n
    omega
  exact Finset.card_pos.1 pos

/-- The committee has at least one term. -/
theorem term_nonempty : Nonempty C.Term := by
  obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset C.Party))
    (n := C.t - 1) (by rw [Finset.card_univ, Fintype.card_fin]; unfold Committee.n; omega)
  exact ⟨⟨T, hT⟩⟩

/-- In an honest run with all operators live, an operator aborts at the first coin with
probability at most `sliceBits / |E|`, when the coin has at least `sliceBits` elements and the
label of the coin is in the window of the session. -/
private theorem firstCoin_abort_le [CharP E 2] [Fintype E] (R : Run C P) (empty : R.D = noCoalition)
    (pre : Program P) (N : ℕ)
    (c : Cut C P (World hs C) (liftNet (honestNet : NetAdversary hs C E)).State)
    (inv : R.CompleteInv real _ pre c) (live : ∀ i, ∃ e, c.1.2 i = some e)
    (window : R.window (R.label pre)) (wide : sliceBits ≤ coins N) :
    Pr{let x ← (cutPhase R.D (liftNet honestNet) 1 (firstCoinAt (hiddenHash real R.D) K N) c)}[
      ∃ j, x.1.2 j = none] ≤ ENNReal.ofReal (coinFailure (E := E) (halvings N)) := by
  have fresh : FreshFrom R (R.label pre) c.2 := inv.2.choose_spec.2.2.1
  have wide' : sliceBits ≤ coins N + Nat.clog 2 (viewBitsOf N) := wide.trans (Nat.le_add_right _ _)
  let S : Finset (StreamInput C) := Finset.univ.biUnion fun T =>
    (Finset.range (elementBits * (coins N + Nat.clog 2 (viewBitsOf N)))).image fun pos =>
      (((.term T : KeyName C), R.dealing.seed T), R.label pre, 1, pos)
  let Ev : (StreamInput C → Bit) → Prop := fun f =>
    ∃ b ∈ Finset.range sliceBits, coinValue K R.dealing.seed (R.label pre) f b = 0
  have bound : ∀ b j, b < (coins N + Nat.clog 2 (viewBitsOf N)) → elementBits * b + (j : Fin elementBits) < elementBits * (coins N + Nat.clog 2 (viewBitsOf N)) :=
    fun b j hb => by
      have := j.isLt
      have : elementBits * (b + 1) ≤ elementBits * (coins N + Nat.clog 2 (viewBitsOf N)) := Nat.mul_le_mul_left _ hb
      rw [Nat.mul_succ] at this
      omega
  have cellMem : ∀ T b j, b < (coins N + Nat.clog 2 (viewBitsOf N)) → coinCell R.dealing.seed (R.label pre) T b j ∈ S :=
    fun T b j hb => Finset.mem_biUnion.2 ⟨T, Finset.mem_univ _,
      Finset.mem_image.2 ⟨_, Finset.mem_range.2 (bound b j hb), rfl⟩⟩
  have local_ : ∀ f g, (∀ x ∈ S, f x = g x) → Ev f → Ev g := by
    rintro f g h ⟨b, hb, hv⟩
    refine ⟨b, hb, ?_⟩
    have e : coinValue K R.dealing.seed (R.label pre) f b =
        coinValue K R.dealing.seed (R.label pre) g b := by
      unfold coinValue
      refine Finset.sum_congr rfl fun T _ => ?_
      congr 1
      funext j
      exact h _ (cellMem T b j (lt_of_lt_of_le (Finset.mem_range.1 hb) wide'))
    rw [← e]
    exact hv
  refine le_trans (prEvent_mono_of_support _ _ (fun z => (∀ x ∈ S, (z.2.2 x).isSome) ∧
    Ev (fun x => (z.2.2 x).getD 0)) fun z hz abort => ?_)
    (le_trans (prEvent_cutPhase_le_potential local_ _ _ _ _ c) ?_)
  · rw [empty] at hz
    obtain ⟨-, s, -, sched, -⟩ := inv
    obtain ⟨-, settled, h⟩ := coinRound_value real K ((coins N + Nat.clog 2 (viewBitsOf N))) 0 (·.ctx) (·.run.label)
      (fun e τ => firstCoinOut K N e τ) (firstCoinAt (hiddenHash real noCoalition) K N)
      (fun e => by
        rw [firstCoinAt_eq]
        congr 1
        funext rz inbox
        unfold firstCoinOut
        by_cases ok : openShOk K e.ctx (conv K e.ctx rz.1) ((coins N + Nat.clog 2 (viewBitsOf N))) inbox <;> simp [ok])
      c z hz live (fun i e he => by rw [(sched i e he).1]; rfl) (R.label pre)
      (fun i e he => (sched i e he).2.2.2.2.2.2.2.1) R.dealing.seed
      (fun i e T he hT => by simp [(sched i e he).1, contextOf, prssOf, keysOn, hT])
    have cells : ∀ T, (∀ position < elementBits * (coins N + Nat.clog 2 (viewBitsOf N)),
        (z.2.2 ((.term T, R.dealing.seed T), R.label pre, 1, position)).isSome) ∧
        ∀ g < (coins N + Nat.clog 2 (viewBitsOf N)), settledValue z.2 ((elementCodec (hiddenHash real noCoalition) K).draw
          (.term T) (R.dealing.seed T) (R.label pre) 1 ((coins N + Nat.clog 2 (viewBitsOf N)))) (fun _ => 0) g =
          K.encode.symm fun j =>
            (z.2.2 ((.term T, R.dealing.seed T), R.label pre, 1, elementBits * g + j)).getD 0 :=
      fun T => by
        obtain ⟨i, hi⟩ := holders_nonempty T
        exact settled_termDraw real K (settled T i hi)
    refine ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨T, -, hx⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨pos, hpos, rfl⟩ := Finset.mem_image.1 hx
      exact (cells T).1 pos (Finset.mem_range.1 hpos)
    · obtain ⟨j, hj⟩ := abort
      obtain ⟨e, he⟩ := live j
      rw [h j e he] at hj
      unfold firstCoinOut at hj
      split_ifs at hj with test
      push Not at test
      obtain ⟨b, hb, zero⟩ := test
      have hbc : b < coins N + Nat.clog 2 (viewBitsOf N) := lt_of_lt_of_le hb wide'
      refine ⟨b, Finset.mem_range.2 hb, ?_⟩
      rw [vector, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hbc,
        Option.map_some, Option.getD_some] at zero
      rw [← zero]
      unfold coinValue coinCell
      exact Finset.sum_congr rfl fun T _ => ((cells T).2 b hbc).symm
  · obtain ⟨T₀⟩ := term_nonempty (C := C)
    have each : ∀ b ∈ Finset.range sliceBits, Pr{let f ← fillOf S c.2}[
        coinValue K R.dealing.seed (R.label pre) f b = 0] ≤ 1 / Fintype.card E := by
      intro b hb
      have hbc : b < coins N + Nat.clog 2 (viewBitsOf N) :=
        lt_of_lt_of_le (Finset.mem_range.1 hb) wide'
      rw [fillOf, prEvent_map]
      refine prEvent_coinValue_le K S c.2.2 R.dealing.seed (R.label pre) b 0 T₀
        (fun j => cellMem T₀ b j hbc) fun j => ?_
      by_contra hc
      have := fresh _ (Option.ne_none_iff_isSome.1 hc) window
      exact lt_irrefl _ this
    refine (prEvent_exists_finset_le_card_mul _ _ _ each).trans ?_
    have hE : (0 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
    unfold coinFailure
    rw [Finset.card_range]
    calc (sliceBits : ℝ≥0∞) * (1 / Fintype.card E) =
          ENNReal.ofReal ((sliceBits : ℝ) / Fintype.card E) := by
          rw [ENNReal.ofReal_div_of_pos hE, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
            mul_one_div]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))

/-- A check of at least one tuple has at least `sliceBits` coins. -/
theorem sliceBits_le_coins {N : ℕ} (hN : N ≠ 0) : sliceBits ≤ coins N := by
  have length : 8 ≤ sliceLength N := by
    unfold sliceLength
    have h1 : 1 ≤ (N + 2 ^ wordBits - 1) / 2 ^ wordBits :=
      (Nat.le_div_iff_mul_le (by positivity)).2 (by omega)
    have h2 : 1 ≤ ((N + 2 ^ wordBits - 1) / 2 ^ wordBits + 2 ^ sliceBits - 1) / 2 ^ sliceBits :=
      (Nat.le_div_iff_mul_le (by positivity)).2 (by omega)
    omega
  calc sliceBits ≤ 10 := by decide
    _ = Nat.clog 2 (2 ^ 10) := (Nat.clog_pow 2 10 (by norm_num)).symm
    _ ≤ coins N := Nat.clog_mono_right 2 (by
        rw [show (2 : ℕ) ^ 10 = 2 ^ sliceBits * 8 by decide]
        exact Nat.mul_le_mul_left _ length)

/-- The law of the first coin holds. -/
theorem firstCoinLaw [CharP E 2] [Fintype E] : FirstCoinLaw E real K P :=
  fun R pre N c empty inv live window wide => firstCoin_abort_le real K R empty pre N c inv live window wide

end FirstCoinBound

end ThresholdLeanXmss.Mpc
