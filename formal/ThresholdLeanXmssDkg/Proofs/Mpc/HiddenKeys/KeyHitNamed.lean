module

public import ThresholdLeanXmssDkg.Proofs.Mpc.HiddenKeys.KeyBadGuess

/-!
# Hits on a hidden uniform table

A separate table handles calls by name until a byte query guesses a key. Counting the byte
queries bounds the probability of a hit.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {C : Committee} {Q : Type}

/-- **Calls by name**. A stream or a keyed byte cell takes its key from the value of a name. -/
abbrev NamedSpec (C : Committee) (Q : Type) :=
  ((KeyName C × KeyName C × (ℕ × ℕ × ℕ)) →ₒ Bit) + ((KeyName C × Option Q) →ₒ HashOutput)

/-- **World with calls by name**. It extends the stream world with queries that refer to keys
through their names. -/
abbrev NamedWorld (C : Committee) (Q : Type) := unifSpec + (StreamWorld HashSpec C + NamedSpec C Q)

/-- A key and optional index select its stream cell or its indexed byte cell. -/
def cellOf (cell : Seed → Q → HashInput) (k : Seed) : Option Q → HashInput
  | none => streamCell (C := C) k
  | some q => cell k q

/-- **Separate cell tags**. A keyed byte cell determines its key and index and cannot be a
stream cell. -/
structure CellTags (cell : Seed → Q → HashInput) : Prop where
  inj : ∀ k q k' q', cell k q = cell k' q' → k = k' ∧ q = q'
  ne_stream : ∀ k q k', cell k q ≠ streamCell (C := C) k'

/-- With separate cell tags, an encoded cell determines its key and optional index. -/
theorem CellTags.cellOf_inj {cell : Seed → Q → HashInput} (h : CellTags (C := C) cell)
    {k k' : Seed} {o o' : Option Q} (e : cellOf (C := C) cell k o = cellOf (C := C) cell k' o') :
    k = k' ∧ o = o' := by
  rcases o with _ | q <;> rcases o' with _ | q'
  · exact ⟨streamCell_injective (C := C) e, rfl⟩
  · exact (h.ne_stream k' q' k e.symm).elim
  · exact (h.ne_stream k q k' e).elim
  · obtain ⟨h1, h2⟩ := h.inj k q k' q' e
    exact ⟨h1, h2 ▸ rfl⟩

/-- The calls by name with the table `v`. -/
def namedImpl (cell : Seed → Q → HashInput) (v : KeyName C → Seed) :
    QueryImpl (NamedWorld C Q) (OracleComp (unifSpec + StreamWorld HashSpec C)) := fun t =>
  match t with
  | .inl n => query (spec := unifSpec + StreamWorld HashSpec C) (.inl n)
  | .inr (.inl t) => query (spec := unifSpec + StreamWorld HashSpec C) (.inr t)
  | .inr (.inr (.inl x)) =>
    query (spec := unifSpec + StreamWorld HashSpec C) (.inr (.inr ((x.1, v x.2.1), x.2.2)))
  | .inr (.inr (.inr x)) =>
    query (spec := unifSpec + StreamWorld HashSpec C) (.inr (.inl (cellOf (C := C) cell (v x.1) x.2)))

/-- The world with the ghost flag on the calls by name with the table `v`. -/
private def namedHitImpl (aes : Aes) (cell : Seed → Q → HashInput) (names : Finset (KeyName C))
    (v : KeyName C → Seed) : QueryImpl (NamedWorld C Q) (StateT (KeyState C × Bool) ProbComp) :=
  fun t =>
  match t with
  | .inl n => hitImpl aes (· ∈ names) v (.inl n)
  | .inr (.inl t) => hitImpl aes (· ∈ names) v (.inr t)
  | .inr (.inr (.inl x)) => hitImpl aes (· ∈ names) v (.inr (.inr ((x.1, v x.2.1), x.2.2)))
  | .inr (.inr (.inr x)) => hitImpl aes (· ∈ names) v (.inr (.inl (cellOf (C := C) cell (v x.1) x.2)))

private theorem simulateQ_hitImpl_namedImpl (aes : Aes) (cell : Seed → Q → HashInput)
    (names : Finset (KeyName C)) (v : KeyName C → Seed) (t : (NamedWorld C Q).Domain) :
    simulateQ (hitImpl aes (· ∈ names) v) (namedImpl cell v t) = namedHitImpl aes cell names v t := by
  rcases t with n | t | x | x <;> simp [namedImpl, namedHitImpl]

private theorem simulateQ_namedHitImpl (aes : Aes) (cell : Seed → Q → HashInput)
    (names : Finset (KeyName C)) (v : KeyName C → Seed) {β : Type}
    (g : OracleComp (NamedWorld C Q) β) (st : KeyState C × Bool) :
    (simulateQ (namedHitImpl aes cell names v) g).run st =
      (simulateQ (hitImpl aes (· ∈ names) v) (simulateQ (namedImpl cell v) g)).run st := by
  induction g using OracleComp.inductionOn generalizing st with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_bind, simulateQ_hitImpl_namedImpl]
    exact bind_congr fun r => ih r.1 r.2

/-- The call of the world with the stream oracle that a call by name stands for, with the table
`v`. -/
def namedQuery (cell : Seed → Q → HashInput) (v : KeyName C → Seed) :
    (NamedWorld C Q).Domain → (unifSpec + StreamWorld HashSpec C).Domain
  | .inl n => .inl n
  | .inr (.inl t) => .inr t
  | .inr (.inr (.inl x)) => .inr (.inr ((x.1, v x.2.1), x.2.2))
  | .inr (.inr (.inr x)) => .inr (.inl (cellOf (C := C) cell (v x.1) x.2))

/-- A computation by name reaches with each call that its calls stand for. -/
theorem reach_of_simulateQ_namedImpl (cell : Seed → Q → HashInput) (v : KeyName C → Seed)
    {P : (unifSpec + StreamWorld HashSpec C).Domain → Prop} {β : Type} {R : β → Prop}
    (g : OracleComp (NamedWorld C Q) β) (h : Reach P R (simulateQ (namedImpl cell v) g)) :
    Reach (fun t => P (namedQuery cell v t)) R g := by
  induction g using OracleComp.inductionOn with
  | pure a =>
    rw [simulateQ_pure] at h
    exact h
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map] at h
    rcases t with n | t | x | x <;>
    · obtain ⟨h1, h2⟩ := h
      exact ⟨h1, fun u => ih u (h2 u)⟩

/-- The ghost flag grows with the hidden names, when the tables agree on the smaller set. -/
theorem prEvent_hitImpl_mono (aes : Aes) {Hid Hid' : KeyName C → Prop} {val val' : KeyName C → Seed}
    (hH : ∀ n, Hid n → Hid' n ∧ val' n = val n) {β : Type}
    (oa : OracleComp (unifSpec + StreamWorld HashSpec C) β) (s : KeyState C) (b b' : Bool)
    (hb : b = true → b' = true) :
    Pr{let w ← (simulateQ (hitImpl aes Hid val) oa).run (s, b)}[w.2.2 = true] ≤
      Pr{let w ← (simulateQ (hitImpl aes Hid' val') oa).run (s, b')}[w.2.2 = true] := by
  induction oa using OracleComp.inductionOn generalizing s b b' with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, prEvent_pure]
    by_cases h : b = true
    · simp [h, hb h]
    · simp [h]
  | query_bind t k ih =>
    have hhit : hitBool Hid val t = true → hitBool Hid' val' t = true := by
      rcases t with n | x | x
      · simp [hitBool]
      · simp only [hitBool, decide_eq_true_eq]
        rintro ⟨n, hn, rfl⟩
        exact ⟨n, (hH n hn).1, by rw [(hH n hn).2]⟩
      · simp [hitBool]
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_bind, hitImpl, StateT.run_mk, bind_map_left]
    refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun r => ih r.1 r.2 _ _ fun h => ?_
    simp only [Bool.or_eq_true] at h ⊢
    exact h.imp hb hhit

/-! ## The world with a separate table -/

/-- The separate table has one cell per name and optional index. -/
abbrev CellSpec (C : Committee) (Q : Type) := (KeyName C × Option Q) →ₒ HashOutput

/-- **Separate-table state**. It records the byte cache, cells by name, keys seen in ordinary
byte queries and a flag for calls outside the listed names. -/
structure SepState (C : Committee) (Q : Type) where
  hash : HashSpec.QueryCache
  table : (CellSpec C Q).QueryCache
  keys : List Seed
  outside : Bool

/-- The key of a keyed cell. -/
def keyOf (cell : Seed → Q → HashInput) (x : HashInput) : Option Seed :=
  if h : ∃ k o, x = cellOf (C := C) cell k o then some (Classical.choose h) else none

private theorem keyOf_cellOf {cell : Seed → Q → HashInput} (h : CellTags (C := C) cell) (k : Seed)
    (o : Option Q) : keyOf (C := C) cell (cellOf (C := C) cell k o) = some k := by
  have hex : ∃ k' o', cellOf (C := C) cell k o = cellOf (C := C) cell k' o' := ⟨k, o, rfl⟩
  unfold keyOf
  rw [dite_eq_left hex]
  obtain ⟨o', ho'⟩ := Classical.choose_spec hex
  exact congrArg some (h.cellOf_inj ho').1.symm

/-- The world whose calls by name read their own lazy table. It reads no value of a table. A call
outside `names`, a stream of a name under the key of another name, a stream cell by name, or a
stream call that is not by name, raises `outside`. -/
def sepImpl (aes : Aes) (cell : Seed → Q → HashInput) (names : Finset (KeyName C)) :
    QueryImpl (NamedWorld C Q) (StateT (SepState C Q) ProbComp) := fun t =>
  match t with
  | .inl n => StateT.lift (query (spec := unifSpec) n)
  | .inr (.inl (.inl x)) => StateT.mk fun s =>
      (fun r => (r.1, { s with hash := r.2, keys := s.keys ++ (keyOf (C := C) cell x).toList })) <$>
        (HashSpec.randomOracle x).run s.hash
  | .inr (.inl (.inr _)) => StateT.mk fun s => pure ((0 : Bit), { s with outside := true })
  | .inr (.inr (.inl x)) => StateT.mk fun s =>
      if x.1 ∈ names ∧ x.2.1 = x.1 then
        (fun r => (aes.eval (aesKeyOf r.1) x.2.2, { s with table := r.2 })) <$>
          ((CellSpec C Q).randomOracle (x.1, none)).run s.table
      else pure ((0 : Bit), { s with outside := true })
  | .inr (.inr (.inr x)) => StateT.mk fun s =>
      if x.1 ∈ names ∧ x.2 ≠ none then
        (fun r => (r.1, { s with table := r.2 })) <$>
          ((CellSpec C Q).randomOracle x).run s.table
      else (fun u => (u, { s with outside := true })) <$> ($ᵗ HashOutput : ProbComp HashOutput)

/-- **Bad event**. A call falls outside the names or an ordinary keyed byte query uses a listed
table value. -/
def SepBad (names : Finset (KeyName C)) (v : KeyName C → Seed) (s : SepState C Q) : Prop :=
  s.outside = true ∨ ∃ k ∈ s.keys, ∃ n ∈ names, v n = k

/-! ## The map to the byte world -/

section Merge

variable (cell : Seed → Q → HashInput) (names : Finset (KeyName C)) (v : KeyName C → Seed)

/-- The name and the index of a cell keyed by a value of `v` on the names. -/
private def decodeCell (x : HashInput) : Option (KeyName C × Option Q) :=
  if h : ∃ p : KeyName C × Option Q, p.1 ∈ names ∧ x = cellOf (C := C) cell (v p.1) p.2 then
    some (Classical.choose h)
  else none

/-- The name that used a key in the merged state. -/
private def mergeUsed (table : (CellSpec C Q).QueryCache) (k : Seed) : Option (KeyName C) :=
  if h : ∃ n, n ∈ names ∧ v n = k ∧ table (n, none) ≠ none then some (Classical.choose h)
  else none

/-- Merging the caches reads each cell under a listed key value from the separate table. -/
private def sepMerge (s : SepState C Q) : KeyState C × Bool :=
  (⟨QueryCache.ofFn fun x => (match decodeCell cell names v x with
      | some p => (s.table p : Option HashOutput)
      | none => (s.hash x : Option HashOutput) : Option HashOutput),
    mergeUsed names v s.table, false⟩, false)

variable {cell names v}

private theorem decodeCell_eq_some (hc : CellTags (C := C) cell)
    (hinj : ∀ n ∈ names, ∀ n' ∈ names, v n = v n' → n = n') (x : HashInput)
    (p : KeyName C × Option Q) :
    decodeCell cell names v x = some p ↔ p.1 ∈ names ∧ x = cellOf (C := C) cell (v p.1) p.2 := by
  unfold decodeCell
  constructor
  · intro e
    split_ifs at e with h
    cases e
    exact Classical.choose_spec h
  · intro hp
    have h : ∃ p : KeyName C × Option Q, p.1 ∈ names ∧ x = cellOf (C := C) cell (v p.1) p.2 :=
      ⟨p, hp⟩
    rw [dite_eq_left h]
    obtain ⟨h1, h2⟩ := Classical.choose_spec h
    obtain ⟨e1, e2⟩ := hc.cellOf_inj (h2.symm.trans hp.2)
    have := hinj _ h1 _ hp.1 e1
    exact congrArg some (Prod.ext this e2)

private theorem decodeCell_eq_none (x : HashInput) :
    decodeCell cell names v x = none ↔
      ¬ ∃ p : KeyName C × Option Q, p.1 ∈ names ∧ x = cellOf (C := C) cell (v p.1) p.2 := by
  unfold decodeCell
  split_ifs with h <;> simp [h]

private theorem decodeCell_cellOf (hc : CellTags (C := C) cell)
    (hinj : ∀ n ∈ names, ∀ n' ∈ names, v n = v n' → n = n') {n : KeyName C} (hn : n ∈ names)
    (o : Option Q) : decodeCell cell names v (cellOf (C := C) cell (v n) o) = some (n, o) :=
  (decodeCell_eq_some hc hinj _ _).2 ⟨hn, rfl⟩

private theorem mergeUsed_eq_some (hinj : ∀ n ∈ names, ∀ n' ∈ names, v n = v n' → n = n')
    (table : (CellSpec C Q).QueryCache) (k : Seed) (n : KeyName C) :
    mergeUsed names v table k = some n ↔ n ∈ names ∧ v n = k ∧ table (n, none) ≠ none := by
  unfold mergeUsed
  constructor
  · intro e
    split_ifs at e with h
    cases e
    exact Classical.choose_spec h
  · intro hn
    have h : ∃ n, n ∈ names ∧ v n = k ∧ table (n, none) ≠ none := ⟨n, hn⟩
    rw [dite_eq_left h]
    obtain ⟨h1, h2, -⟩ := Classical.choose_spec h
    exact congrArg some (hinj _ h1 _ hn.1 (h2.trans hn.2.1.symm))

private theorem mergeUsed_eq_none (table : (CellSpec C Q).QueryCache) (k : Seed) :
    mergeUsed names v table k = none ↔ ¬ ∃ n, n ∈ names ∧ v n = k ∧ table (n, none) ≠ none := by
  unfold mergeUsed
  split_ifs with h <;> simp [h]

private theorem sepMerge_hash_of_none {x : HashInput} (hx : decodeCell cell names v x = none)
    (s : SepState C Q) : (sepMerge cell names v s).1.hash x = s.hash x := by
  show (match decodeCell cell names v x with
    | some p => (s.table p : Option HashOutput)
    | none => (s.hash x : Option HashOutput) : Option HashOutput) = s.hash x
  rw [hx]

private theorem sepMerge_hash_cellOf (hc : CellTags (C := C) cell)
    (hinj : ∀ n ∈ names, ∀ n' ∈ names, v n = v n' → n = n') {n : KeyName C} (hn : n ∈ names)
    (o : Option Q) (s : SepState C Q) :
    (sepMerge cell names v s).1.hash (cellOf (C := C) cell (v n) o) = s.table (n, o) := by
  show (match decodeCell cell names v (cellOf (C := C) cell (v n) o) with
    | some p => (s.table p : Option HashOutput)
    | none => (s.hash _ : Option HashOutput) : Option HashOutput) = _
  rw [decodeCell_cellOf hc hinj hn o]

end Merge

/-! ## The two worlds are identical until a keyed call at a value of the table -/

/-- One lazy call on two caches that agree at the asked cells, with two maps that agree on each
outcome, has one law. -/
theorem map_randomOracle_run_eq {ι₁ ι₂ α : Type} [DecidableEq ι₁] [DecidableEq ι₂] (x₁ : ι₁)
    (x₂ : ι₂) (c₁ : (ι₁ →ₒ HashOutput).QueryCache) (c₂ : (ι₂ →ₒ HashOutput).QueryCache)
    (h : (c₁ x₁ : Option HashOutput) = c₂ x₂)
    (F : HashOutput × (ι₁ →ₒ HashOutput).QueryCache → α)
    (G : HashOutput × (ι₂ →ₒ HashOutput).QueryCache → α)
    (hsome : ∀ u, (c₁ x₁ : Option HashOutput) = some u → F (u, c₁) = G (u, c₂))
    (hnone : (c₁ x₁ : Option HashOutput) = none →
      ∀ u, F (u, c₁.cacheQuery x₁ u) = G (u, c₂.cacheQuery x₂ u)) :
    F <$> ((ι₁ →ₒ HashOutput).randomOracle x₁).run c₁ =
      G <$> ((ι₂ →ₒ HashOutput).randomOracle x₂).run c₂ := by
  rw [randomOracle.run_eq, randomOracle.run_eq]
  cases h1 : (c₁ x₁ : Option HashOutput) with
  | some u =>
    have h2 : (c₂ x₂ : Option HashOutput) = some u := h ▸ h1
    simp only [h2, map_pure]
    exact congrArg pure (hsome u h1)
  | none =>
    have h2 : (c₂ x₂ : Option HashOutput) = none := h ▸ h1
    simp only [h2, map_bind, map_pure]
    exact bind_congr fun u => congrArg pure (hnone h1 u)

section Dominated

variable (aes : Aes) {cell : Seed → Q → HashInput} {names : Finset (KeyName C)}
  {v : KeyName C → Seed}

/-- A byte call off the cells keyed by the values of `v` reads no used cell and raises no ghost
flag in the merged state. -/
private theorem sepMerge_byte_clean (hinj : ∀ n ∈ names, ∀ n' ∈ names, v n = v n' → n = n') {x : HashInput}
    (hx : ¬ ∃ p : KeyName C × Option Q, p.1 ∈ names ∧ x = cellOf (C := C) cell (v p.1) p.2)
    (s : SepState C Q) :
    ¬ (sepMerge cell names v s).1.UsedCell x ∧
      hitBool (C := C) (· ∈ names) v (.inr (.inl x)) = false := by
  refine ⟨fun ⟨k, hk, e⟩ => ?_, ?_⟩
  · obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.1 hk
    obtain ⟨hn1, hn2, -⟩ := (mergeUsed_eq_some hinj s.table k n).1 hn
    exact hx ⟨(n, none), hn1, hn2 ▸ e⟩
  · simp only [hitBool, decide_eq_false_iff_not]
    rintro ⟨n, hn, e⟩
    exact hx ⟨(n, none), hn, e⟩

/-- The merged state after a byte call off the cells keyed by the values of `v`. -/
private theorem sepMerge_cacheQuery_hash {x : HashInput} (hx : decodeCell cell names v x = none)
    (s : SepState C Q) (u : HashOutput) (keys : List Seed) :
    sepMerge cell names v { s with hash := s.hash.cacheQuery x u, keys := keys } =
      ({ (sepMerge cell names v s).1 with
          hash := (sepMerge cell names v s).1.hash.cacheQuery x u }, false) := by
  refine Prod.ext (KeyState.ext (QueryCache.ext fun y => ?_) rfl rfl) rfl
  by_cases hy : y = x
  · subst hy
    simp only [QueryCache.cacheQuery_self]
    rw [sepMerge_hash_of_none hx]
    simp
  · simp only [QueryCache.cacheQuery_of_ne _ _ hy]
    show (match decodeCell cell names v y with
      | some p => (s.table p : Option HashOutput)
      | none => ((s.hash.cacheQuery x u) y : Option HashOutput) : Option HashOutput) =
      (match decodeCell cell names v y with
      | some p => (s.table p : Option HashOutput)
      | none => (s.hash y : Option HashOutput) : Option HashOutput)
    rw [QueryCache.cacheQuery_of_ne _ _ hy]

/-- The merged state after a call by name at the cell `(n, o)`. -/
private theorem sepMerge_cacheQuery_table (hc : CellTags (C := C) cell)
    (hinj : ∀ n ∈ names, ∀ n' ∈ names, v n = v n' → n = n') {n : KeyName C} (hn : n ∈ names)
    (o : Option Q) (s : SepState C Q) (u : HashOutput) :
    (sepMerge cell names v { s with table := s.table.cacheQuery (n, o) u }).1.hash =
      (sepMerge cell names v s).1.hash.cacheQuery (cellOf (C := C) cell (v n) o) u := by
  refine QueryCache.ext fun y => ?_
  by_cases hy : y = cellOf (C := C) cell (v n) o
  · subst hy
    rw [QueryCache.cacheQuery_self, sepMerge_hash_cellOf hc hinj hn]
    exact QueryCache.cacheQuery_self _ _ _
  · rw [QueryCache.cacheQuery_of_ne _ _ hy]
    show (match decodeCell cell names v y with
      | some p => ((s.table.cacheQuery (n, o) u) p : Option HashOutput)
      | none => (s.hash y : Option HashOutput) : Option HashOutput) =
      (match decodeCell cell names v y with
      | some p => (s.table p : Option HashOutput)
      | none => (s.hash y : Option HashOutput) : Option HashOutput)
    cases hd : decodeCell cell names v y with
    | none => rfl
    | some p =>
      have hp : p ≠ (n, o) := by
        rintro rfl
        exact hy ((decodeCell_eq_some hc hinj y _).1 hd).2
      exact QueryCache.cacheQuery_of_ne _ _ hp

/-- The used keys of the merged state after the first stream by name of `n`. -/
private theorem mergeUsed_cacheQuery (hinj : ∀ n ∈ names, ∀ n' ∈ names, v n = v n' → n = n')
    {n : KeyName C} (hn : n ∈ names) (table : (CellSpec C Q).QueryCache)
    (htab : (table (n, none) : Option HashOutput) = none) (u : HashOutput) :
    mergeUsed names v (table.cacheQuery (n, none) u) =
      markUsed (mergeUsed names v table) (v n) n := by
  have hu : mergeUsed names v table (v n) = none := by
    rw [mergeUsed_eq_none]
    rintro ⟨m, hm, e, hne⟩
    rw [hinj _ hm _ hn e] at hne
    exact hne htab
  rw [markUsed_of_none n hu]
  funext k
  by_cases hk : k = v n
  · subst hk
    rw [Function.update_self]
    exact (mergeUsed_eq_some hinj _ _ n).2 ⟨hn, rfl, by simp⟩
  · rw [Function.update_of_ne hk]
    have hiff : ∀ m, (m ∈ names ∧ v m = k ∧ (table.cacheQuery (n, none) u) (m, none) ≠ none) ↔
        (m ∈ names ∧ v m = k ∧ table (m, none) ≠ none) := fun m => by
      by_cases hm : m = n
      · subst hm
        exact ⟨fun h => (hk h.2.1.symm).elim, fun h => (hk h.2.1.symm).elim⟩
      · have hne : ((m, none) : KeyName C × Option Q) ≠ (n, none) := fun e =>
          hm (Prod.ext_iff.1 e).1
        rw [QueryCache.cacheQuery_of_ne _ _ hne]
    cases h : mergeUsed names v table k with
    | none =>
      rw [mergeUsed_eq_none] at h ⊢
      simpa only [hiff] using h
    | some m =>
      rw [mergeUsed_eq_some hinj] at h ⊢
      exact (hiff m).2 h

/-- A later stream by name of `n` keeps the used keys of the merged state. -/
private theorem markUsed_mergeUsed (hinj : ∀ n ∈ names, ∀ n' ∈ names, v n = v n' → n = n')
    {n : KeyName C} (hn : n ∈ names) (table : (CellSpec C Q).QueryCache)
    (htab : (table (n, none) : Option HashOutput) ≠ none) :
    markUsed (mergeUsed names v table) (v n) n = mergeUsed names v table :=
  markUsed_of_ne_none n (by
    rw [(mergeUsed_eq_some hinj _ _ n).2 ⟨hn, rfl, htab⟩]
    exact Option.some_ne_none _)

/-- A stream by name of `n` has no risk in the merged state. -/
private theorem not_streamRisk_sepMerge (hc : CellTags (C := C) cell)
    (hinj : ∀ n ∈ names, ∀ n' ∈ names, v n = v n' → n = n') {n : KeyName C} (hn : n ∈ names)
    (s : SepState C Q) : ¬ (sepMerge cell names v s).1.StreamRisk n (v n) := by
  rintro (⟨hu, hcell⟩ | ⟨m, hm, hne⟩)
  · have h1 : (sepMerge cell names v s).1.hash (cellOf (C := C) cell (v n) none) ≠ none := hcell
    rw [sepMerge_hash_cellOf hc hinj hn] at h1
    exact (mergeUsed_eq_none (names := names) (v := v) s.table (v n)).1 hu ⟨n, hn, rfl, h1⟩
  · obtain ⟨hm1, hm2, -⟩ := (mergeUsed_eq_some hinj s.table (v n) m).1 hm
    exact hne (hinj _ hm1 _ hn hm2)

/-- A call by name at an index keeps the used keys of the merged state. -/
private theorem mergeUsed_cacheQuery_some (table : (CellSpec C Q).QueryCache) (n : KeyName C) (q : Q)
    (u : HashOutput) :
    mergeUsed names v (table.cacheQuery (n, some q) u) = mergeUsed names v table := by
  have hne : ∀ m : KeyName C, ((m, none) : KeyName C × Option Q) ≠ (n, some q) := fun m e => by
    cases (Prod.ext_iff.1 e).2
  unfold mergeUsed
  simp only [QueryCache.cacheQuery_of_ne _ _ (hne _)]

/-- From a good state, one separate-table query either triggers the bad event or has the
byte-world law after merging the tables. -/
private theorem sepImpl_dominated (hc : CellTags (C := C) cell)
    (hinj : ∀ n ∈ names, ∀ n' ∈ names, v n = v n' → n = n') :
    QueryImpl.DominatedUntilBad (sepImpl aes cell names) (namedHitImpl aes cell names v)
      (sepMerge cell names v) (fun _ => True) (SepBad names v) := by
  have eqd : ∀ {β : Type} {a b : ProbComp β}, a = b → a =ᵈ b := fun h => h ▸ EvalDistEq.rfl
  refine dominatedUntilBad_of_evalDistEq_or_bad _ _ _ _ _ fun t s _ hbad => ?_
  rcases t with n | (x | x) | x | x
  · right
    refine eqd ?_
    simp only [sepImpl, namedHitImpl, hitImpl, byteKeyImpl, hitBool, StateT.run_lift,
      StateT.run_mk, map_bind, map_pure, Prod.map, id, Bool.or_false]
    rfl
  · by_cases hx : ∃ p : KeyName C × Option Q, p.1 ∈ names ∧ x = cellOf (C := C) cell (v p.1) p.2
    · left
      obtain ⟨p, hp, rfl⟩ := hx
      intro z hz
      simp only [sepImpl, StateT.run_mk, support_map, Set.mem_image] at hz
      obtain ⟨r, -, rfl⟩ := hz
      refine Or.inr ⟨v p.1, ?_, p.1, hp, rfl⟩
      simp [keyOf_cellOf hc]
    · right
      refine eqd ?_
      have hd : decodeCell cell names v x = none := (decodeCell_eq_none x).2 hx
      obtain ⟨hused, hhit⟩ := sepMerge_byte_clean hinj hx s
      simp only [sepImpl, namedHitImpl, hitImpl, byteKeyImpl, keyHashStep, StateT.run_mk,
        Functor.map_map, hhit, Bool.or_false]
      refine map_randomOracle_run_eq x x s.hash _ (sepMerge_hash_of_none hd s).symm _ _
        (fun u _ => ?_) (fun _ u => ?_)
      · refine Prod.ext rfl (Prod.ext (KeyState.ext rfl rfl ?_) rfl)
        rw [decide_eq_false hused]
        rfl
      · rw [Prod.map, id, sepMerge_cacheQuery_hash hd s u]
        refine Prod.ext rfl (Prod.ext (KeyState.ext rfl rfl ?_) rfl)
        rw [decide_eq_false hused]
        rfl
  · left
    intro z hz
    simp only [sepImpl, StateT.run_mk, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Or.inl rfl
  · by_cases hx : x.1 ∈ names ∧ x.2.1 = x.1
    · right
      refine eqd ?_
      obtain ⟨name, n, i⟩ := x
      obtain ⟨hn, rfl⟩ : name ∈ names ∧ name = n := ⟨hx.1, hx.2.symm⟩
      have hrisk := not_streamRisk_sepMerge hc hinj hn s
      simp only [sepImpl, namedHitImpl, hitImpl, byteKeyImpl, StateT.run_mk, hn, and_self, reduceIte,
        Functor.map_map, hitBool, Bool.or_false, decide_eq_false hrisk]
      refine map_randomOracle_run_eq (name, none) (streamCell (C := C) (v name)) s.table _
        (sepMerge_hash_cellOf hc hinj hn none s).symm _ _ (fun u hu => ?_) (fun hnone u => ?_)
      · refine Prod.ext rfl (Prod.ext (KeyState.ext rfl ?_ rfl) rfl)
        exact (markUsed_mergeUsed hinj hn s.table (by rw [hu]; exact Option.some_ne_none _)).symm
      · refine Prod.ext rfl (Prod.ext (KeyState.ext ?_ ?_ rfl) rfl)
        · exact sepMerge_cacheQuery_table hc hinj hn none s u
        · exact mergeUsed_cacheQuery hinj hn s.table hnone u
    · left
      intro z hz
      simp only [sepImpl, StateT.run_mk, hx, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact Or.inl rfl
  · by_cases hx : x.1 ∈ names ∧ x.2 ≠ none
    · right
      refine eqd ?_
      obtain ⟨m, o⟩ := x
      obtain ⟨hn, ho⟩ : m ∈ names ∧ o ≠ none := hx
      obtain ⟨q, rfl⟩ := Option.ne_none_iff_exists'.1 ho
      have hx' : m ∈ names ∧ some q ≠ none := ⟨hn, Option.some_ne_none q⟩
      have hused : ¬ (sepMerge cell names v s).1.UsedCell (cellOf (C := C) cell (v m) (some q)) :=
        fun ⟨k, _, e⟩ => hc.ne_stream _ _ k e
      have hhit : hitBool (C := C) (· ∈ names) v
          (.inr (.inl (cellOf (C := C) cell (v m) (some q)))) = false := by
        simp only [hitBool, decide_eq_false_iff_not]
        rintro ⟨m, -, e⟩
        exact hc.ne_stream _ _ _ e
      simp only [sepImpl, namedHitImpl, hitImpl, byteKeyImpl, keyHashStep, StateT.run_mk,
        eq_true hx', ↓reduceIte, Functor.map_map, hhit, Bool.or_false]
      refine map_randomOracle_run_eq (m, some q) (cellOf (C := C) cell (v m) (some q)) s.table _
        (sepMerge_hash_cellOf hc hinj hn (some q) s).symm _ _ (fun u _ => ?_) (fun _ u => ?_)
      · refine Prod.ext rfl (Prod.ext (KeyState.ext rfl rfl ?_) rfl)
        rw [decide_eq_false hused]
        rfl
      · refine Prod.ext rfl (Prod.ext (KeyState.ext ?_ ?_ ?_) rfl)
        · exact sepMerge_cacheQuery_table hc hinj hn (some q) s u
        · exact mergeUsed_cacheQuery_some s.table m q u
        · rw [decide_eq_false hused]
          rfl
    · left
      intro z hz
      simp only [sepImpl, StateT.run_mk, hx, ↓reduceIte, support_map, Set.mem_image] at hz
      obtain ⟨u, -, rfl⟩ := hz
      exact Or.inl rfl

/-- The bad event of the world with a separate table never falls. -/
private theorem sepImpl_preservesBad :
    QueryImpl.PreservesInv (sepImpl aes cell names) (SepBad (Q := Q) names v) := by
  intro t s hs z hz
  rcases t with n | (x | x) | x | x
  · simp only [sepImpl, StateT.run_lift, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff] at hz
    obtain ⟨_, -, rfl⟩ := hz
    exact hs
  · simp only [sepImpl, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨r, -, rfl⟩ := hz
    rcases hs with h | ⟨k, hk, n, hn, e⟩
    · exact Or.inl h
    · exact Or.inr ⟨k, List.mem_append_left _ hk, n, hn, e⟩
  · simp only [sepImpl, StateT.run_mk, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Or.inl rfl
  · simp only [sepImpl, StateT.run_mk] at hz
    split_ifs at hz
    · simp only [support_map, Set.mem_image] at hz
      obtain ⟨r, -, rfl⟩ := hz
      exact hs
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact Or.inl rfl
  · simp only [sepImpl, StateT.run_mk] at hz
    split_ifs at hz
    · simp only [support_map, Set.mem_image] at hz
      obtain ⟨r, -, rfl⟩ := hz
      exact hs
    · simp only [support_map, Set.mem_image] at hz
      obtain ⟨u, -, rfl⟩ := hz
      exact Or.inl rfl

/-- If the keyed cells under the listed values start empty, the bad event in the separate-table
world bounds the byte-world hit probability. -/
private theorem prEvent_namedHit_le_sepBad (hc : CellTags (C := C) cell)
    (hinj : ∀ n ∈ names, ∀ n' ∈ names, v n = v n' → n = n') {β : Type}
    (g : OracleComp (NamedWorld C Q) β) (s : SepState C Q) :
    Pr{let w ← (simulateQ (namedHitImpl aes cell names v) g).run (sepMerge cell names v s)}[
        w.2.2 = true] ≤
      Pr{let z ← (simulateQ (sepImpl aes cell names) g).run s}[SepBad names v z.2] := by
  refine le_trans ((sepImpl_dominated aes hc hinj).prEvent_simulateQ_run_le_map_or_bad
    (fun _ _ _ _ _ => trivial) (sepImpl_preservesBad aes) g s trivial
    (fun w => w.2.2 = true)) (prEvent_mono _ _ _ fun z h => ?_)
  rcases h with h | h
  · exact absurd h (by simp [sepMerge])
  · exact h

end Dominated

/-! ## The count of the keyed calls and the bound -/

/-- **Allowed calls by name**. Streams use listed names and their assigned keys. A byte call by
name uses a listed name and avoids stream cells. Ordinary coins and byte calls are allowed. -/
def NamedIn (names : Finset (KeyName C)) : (NamedWorld C Q).Domain → Prop
  | .inr (.inl (.inr _)) => False
  | .inr (.inr (.inl x)) => x.1 ∈ names ∧ x.2.1 = x.1
  | .inr (.inr (.inr x)) => x.1 ∈ names ∧ x.2 ≠ none
  | _ => True

/-- A byte call at a cell keyed by a key outside the fixed keys `F`. -/
def KeyedByte (cell : Seed → Q → HashInput) (F : Finset Seed) : (NamedWorld C Q).Domain → Prop
  | .inr (.inl (.inl x)) => ∃ k o, x = cellOf (C := C) cell k o ∧ k ∉ F
  | _ => False

private theorem keyOf_eq_none {cell : Seed → Q → HashInput} {x : HashInput}
    (hx : ¬ ∃ k o, x = cellOf (C := C) cell k o) : keyOf (C := C) cell x = none := by
  unfold keyOf
  rw [dite_eq_right_iff]
  exact fun h => (hx h).elim

section Count

variable (aes : Aes) {cell : Seed → Q → HashInput} (names : Finset (KeyName C))

/-- Queries restricted to the listed names leave the outside flag clear. Each counted byte query
can add at most one key outside the exempt set. -/
theorem sepImpl_count (hc : CellTags (C := C) cell) (F : Finset Seed) {β : Type} (g : OracleComp (NamedWorld C Q) β) :
    ∀ n : ℕ, Reach (NamedIn names) (fun _ => True) g →
      IsQueryBoundP g (KeyedByte (C := C) cell F) n →
      ∀ (s : SepState C Q), s.outside = false →
        ∀ z ∈ support ((simulateQ (sepImpl aes cell names) g).run s),
          z.2.outside = false ∧
            ∃ X : Finset Seed, X.card ≤ n ∧ ∀ k ∈ z.2.keys, k ∈ s.keys ∨ k ∈ F ∨ k ∈ X := by
  induction g using OracleComp.inductionOn with
  | pure a =>
    intro n _ _ s hs z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨hs, ∅, by simp, fun k hk => Or.inl hk⟩
  | query_bind t cont ih =>
    intro n hr hn s hs z hz
    obtain ⟨ht, hk⟩ : NamedIn names t ∧ ∀ u, Reach (NamedIn names) (fun _ => True) (cont u) := hr
    rw [isQueryBoundP_query_bind_iff] at hn
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_bind, support_bind, Set.mem_iUnion, exists_prop] at hz
    obtain ⟨z1, hz1, hz⟩ := hz
    rcases t with m | (x | x) | x | x
    · have hs1 : z1.2 = s := by
        simp only [sepImpl, StateT.run_lift, support_bind, support_pure, Set.mem_iUnion,
          Set.mem_singleton_iff, exists_prop] at hz1
        obtain ⟨_, _, rfl⟩ := hz1
        rfl
      have hcount : ¬ KeyedByte (C := C) cell F (.inl m) := id
      have h := ih z1.1 n (hk z1.1) (by simpa [hcount] using hn.2 z1.1) z1.2 (hs1 ▸ hs) z hz
      rw [hs1] at h
      exact h
    · simp only [sepImpl, StateT.run_mk, support_map, Set.mem_image] at hz1
      obtain ⟨r, -, rfl⟩ := hz1
      by_cases hx : ∃ k o, x = cellOf (C := C) cell k o
      · obtain ⟨k, o, rfl⟩ := hx
        have hkey : keyOf (C := C) cell (cellOf (C := C) cell k o) = some k := keyOf_cellOf hc k o
        by_cases hkF : k ∈ F
        · have hcount : ¬ KeyedByte (C := C) cell F (.inr (.inl (.inl (cellOf (C := C) cell k o)))) :=
            fun ⟨k', o', e, hk'⟩ => hk' ((hc.cellOf_inj e).1 ▸ hkF)
          obtain ⟨h1, X, hX, hmem⟩ :=
            ih r.1 n (hk r.1) (by simpa [hcount] using hn.2 r.1) _ (by exact hs) z hz
          refine ⟨h1, X, hX, fun k' hk' => ?_⟩
          rcases hmem k' hk' with h | h | h
          · simp only [hkey, Option.toList_some, List.mem_append, List.mem_singleton] at h
            rcases h with h | rfl
            · exact Or.inl h
            · exact Or.inr (Or.inl hkF)
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        · have hcount : KeyedByte (C := C) cell F (.inr (.inl (.inl (cellOf (C := C) cell k o)))) :=
            ⟨k, o, rfl, hkF⟩
          have hn1 : 0 < n := hn.1.resolve_left (not_not.2 hcount)
          obtain ⟨h1, X, hX, hmem⟩ :=
            ih r.1 (n - 1) (hk r.1) (by simpa [hcount] using hn.2 r.1) _ (by exact hs) z hz
          refine ⟨h1, insert k X, (Finset.card_insert_le k X).trans (by omega), fun k' hk' => ?_⟩
          rcases hmem k' hk' with h | h | h
          · simp only [hkey, Option.toList_some, List.mem_append, List.mem_singleton] at h
            rcases h with h | rfl
            · exact Or.inl h
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem h))
      · have hcount : ¬ KeyedByte (C := C) cell F (.inr (.inl (.inl x))) :=
          fun ⟨k, o, e, _⟩ => hx ⟨k, o, e⟩
        have h := ih r.1 n (hk r.1) (by simpa [hcount] using hn.2 r.1) _ (by exact hs) z hz
        simpa [keyOf_eq_none hx] using h
    · exact ht.elim
    · have hx : x.1 ∈ names ∧ x.2.1 = x.1 := ht
      simp only [sepImpl, StateT.run_mk, eq_true hx, ↓reduceIte, support_map, Set.mem_image] at hz1
      obtain ⟨r, -, rfl⟩ := hz1
      have hcount : ¬ KeyedByte (C := C) cell F (.inr (.inr (.inl x))) := id
      have h := ih (aes.eval (aesKeyOf r.1) x.2.2) n (hk _) (by simpa [hcount] using hn.2 _) _
        (by exact hs) z hz
      exact h
    · have hx : x.1 ∈ names ∧ x.2 ≠ none := ht
      simp only [sepImpl, StateT.run_mk, eq_true hx, ↓reduceIte, support_map, Set.mem_image] at hz1
      obtain ⟨r, -, rfl⟩ := hz1
      have hcount : ¬ KeyedByte (C := C) cell F (.inr (.inr (.inr x))) := id
      have h := ih r.1 n (hk _) (by simpa [hcount] using hn.2 _) _ (by exact hs) z hz
      exact h

end Count

section Bound

variable (aes : Aes) {cell : Seed → Q → HashInput} {names : Finset (KeyName C)}

/-- The start state of the world with a separate table, from a state of the byte world. -/
def sepInit (s : KeyState C) : SepState C Q := ⟨s.hash, ∅, [], false⟩

/-- The merge of the start state is the start state of the byte world when its keyed cells at the
values of `v` have no answer. -/
private theorem sepMerge_sepInit (hc : CellTags (C := C) cell) {v : KeyName C → Seed}
    (hinj : ∀ n ∈ names, ∀ n' ∈ names, v n = v n' → n = n') (s : KeyState C)
    (hu : ∀ k, s.used k = none) (hb : s.bad = false)
    (hcell : ∀ n ∈ names, ∀ o, s.hash (cellOf (C := C) cell (v n) o) = none) :
    sepMerge cell names v (sepInit (Q := Q) s) = (s, false) := by
  refine Prod.ext (KeyState.ext (QueryCache.ext fun x => ?_) (funext fun k => ?_) hb.symm) rfl
  · show (match decodeCell cell names v x with
      | some p => ((∅ : (CellSpec C Q).QueryCache) p : Option HashOutput)
      | none => (s.hash x : Option HashOutput) : Option HashOutput) = s.hash x
    cases hd : decodeCell cell names v x with
    | none => rfl
    | some p =>
      obtain ⟨hp, rfl⟩ := (decodeCell_eq_some hc hinj x p).1 hd
      exact (hcell p.1 hp p.2).symm
  · show mergeUsed names v (∅ : (CellSpec C Q).QueryCache) k = s.used k
    rw [hu k, mergeUsed_eq_none]
    rintro ⟨n, -, -, h⟩
    exact h rfl

/-- For a table injective on the listed names, a hit requires a listed value among the recorded
keys or the initial forbidden keys. -/
theorem prEvent_namedHit_le_keys (hc : CellTags (C := C) cell) {v : KeyName C → Seed}
    (hinj : ∀ n ∈ names, ∀ n' ∈ names, v n = v n' → n = n') {β : Type}
    (g : OracleComp (NamedWorld C Q) β) (s : KeyState C) (hu : ∀ k, s.used k = none)
    (hb : s.bad = false) (S : Finset Seed)
    (hS : ∀ k o, s.hash (cellOf (C := C) cell k o) ≠ none → k ∈ S) :
    Pr{let w ← (simulateQ (hitImpl aes (· ∈ names) v) (simulateQ (namedImpl cell v) g)).run
        (s, false)}[w.2.2 = true] ≤
      Pr{let z ← (simulateQ (sepImpl aes cell names) g).run (sepInit (Q := Q) s)}[
        SepBad names v z.2 ∨ ∃ n ∈ names, v n ∈ S] := by
  by_cases hhit : ∃ n ∈ names, v n ∈ S
  · rw [prEvent_eq_one_of_forall_mem_support _ _ fun z _ => Or.inr hhit]
    exact prEvent_le_one _
  · have hcell : ∀ n ∈ names, ∀ o, s.hash (cellOf (C := C) cell (v n) o) = none :=
      fun n hn o => by
        by_contra h
        exact hhit ⟨n, hn, hS _ _ h⟩
    rw [← sepMerge_sepInit hc hinj s hu hb hcell, ← simulateQ_namedHitImpl]
    exact (prEvent_namedHit_le_sepBad aes hc hinj g _).trans
      (prEvent_mono _ _ _ fun z h => Or.inl h)

end Bound

end ThresholdLeanXmss.Mpc
