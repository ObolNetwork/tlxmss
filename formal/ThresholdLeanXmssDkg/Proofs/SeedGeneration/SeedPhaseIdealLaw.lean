module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.SeedPhaseIdealSplit

/-!
# The drawn hidden cells give fresh private values

If the hidden cells of the parts are pairwise different, the private values that their draws give
have the law of `samplePriv` on the hidden entries.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.SeedGeneration

open ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.Hash.Keccak (digestEquiv Lanes4)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {C : Committee}

/-- **Hidden entry** of the private values. Its index selects a commitment, a term or a pair. -/
inductive HiddenEntry (C : Committee) where
  | commit (i j : C.Party)
  | term (T : C.Term)
  | pair (p : C.Pair)

namespace HiddenEntry

/-- The value of the entry `k` in the private values `priv`. -/
def get : HiddenEntry C → SeedPriv C → Seed
  | .commit i j, priv => priv.commit i j
  | .term T, priv => priv.term T
  | .pair p, priv => priv.pair p

/-- The private values `priv` with the value `x` at the entry `k`. -/
def set : HiddenEntry C → Seed → SeedPriv C → SeedPriv C
  | .commit i j, x, priv =>
    { priv with commit := Function.update priv.commit i (Function.update (priv.commit i) j x) }
  | .term T, x, priv => { priv with term := Function.update priv.term T x }
  | .pair p, x, priv => { priv with pair := Function.update priv.pair p x }

/-- The entry is hidden from the coalition `D`. -/
private def IsHidden (D : Coalition C) : HiddenEntry C → Prop
  | .commit i j => i ∉ D.1 ∧ j ∉ D.1
  | .term T => ¬ KnownTo D.1 T
  | .pair p => p.1.1 ∉ D.1 ∧ p.1.2 ∉ D.1

/-- The cell that `cachedPriv` reads for the entry. -/
def cell (own : C.Party → Parts C) : HiddenEntry C → HashInput
  | .commit i j => commitBytes .seedGen i j (revealTo .seedGen (own i) i j)
  | .term T => deriveBytes .seedGen .term
      ((C.parties.filter (· ∈ C.holders T)).map fun j => (own j).term T)
  | .pair p => deriveBytes .seedGen .pair [(own p.1.1).pair p.1.2, (own p.1.2).pair p.1.1]

/-- Reading the entry that was set returns the supplied value. -/
theorem get_set_self (k : HiddenEntry C) (x : Seed) (priv : SeedPriv C) :
    k.get (k.set x priv) = x := by
  cases k <;> simp [get, set]

/-- Updating a different entry preserves the selected value. -/
theorem get_set_of_ne {k k' : HiddenEntry C} (h : k ≠ k') (x : Seed) (priv : SeedPriv C) :
    k.get (k'.set x priv) = k.get priv := by
  cases k <;> cases k' <;> simp_all [get, set, Function.update_apply]
  split_ifs <;> simp_all

end HiddenEntry

/-- The hidden entries of the coalition `D`, in the order of `idealHiddenCells`. -/
private def hiddenEntries (D : Coalition C) : List (HiddenEntry C) :=
  ((C.parties.filter (· ∉ D.1)).flatMap fun i =>
      (C.parties.filter (· ∉ D.1)).map fun j => HiddenEntry.commit i j) ++
    (C.terms.filter fun T => ¬ KnownTo D.1 T).map HiddenEntry.term ++
    ((Finset.univ : Finset C.Pair).toList.filter fun p => p.1.1 ∉ D.1 ∧ p.1.2 ∉ D.1).map
      HiddenEntry.pair

private theorem idealHiddenCells_eq_map (D : Coalition C) (own : C.Party → Parts C) :
    idealHiddenCells D own = (hiddenEntries D).map (HiddenEntry.cell own) := by
  simp only [idealHiddenCells, hiddenEntries, List.map_append, List.map_flatMap, List.map_map]
  rfl

private theorem mem_hiddenEntries {D : Coalition C} {k : HiddenEntry C} :
    k ∈ hiddenEntries D ↔ k.IsHidden D := by
  cases k <;> simp [hiddenEntries, HiddenEntry.IsHidden, Committee.parties, Committee.terms]

/-- Each private entry reads the seed at its corresponding cache cell. -/
theorem cachedPriv_get (own : C.Party → Parts C) (v0 : HashInput → HashOutput) (k : HiddenEntry C) :
    k.get (cachedPriv own v0) = Lanes4.read ⟨(digestEquiv (v0 (k.cell own))).toArray⟩ 0 := by
  cases k <;> rfl

private theorem privAgree_iff {D : Coalition C} {priv priv' : SeedPriv C} :
    PrivAgree D priv priv' ↔ ∀ k : HiddenEntry C, k.IsHidden D → k.get priv = k.get priv' := by
  constructor
  · rintro ⟨hc, ht, hp⟩ k hk
    cases k with
    | commit i j => exact hc i j hk.1 hk.2
    | term T => exact ht T hk
    | pair p => exact hp p hk.1 hk.2
  · intro h
    exact ⟨fun i j hi hj => h (.commit i j) ⟨hi, hj⟩, fun T hT => h (.term T) hT,
      fun p h1 h2 => h (.pair p) ⟨h1, h2⟩⟩

/-- A fresh seed. -/
def seedLaw : ProbComp Seed := Tsig.lanes4 <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))

/-- The private values `priv` with a fresh seed at each entry of `L`, one entry after the other. -/
def drawHidden : List (HiddenEntry C) → SeedPriv C → ProbComp (SeedPriv C)
  | [], priv => pure priv
  | k :: L, priv => seedLaw >>= fun x => drawHidden L (k.set x priv)

/-- A computation that reads only the hidden entries, after fresh seeds at the entries of `L`,
reads only the hidden entries outside `L` of the start values. -/
private theorem drawHidden_bind_eq {D : Coalition C} {β : Type} (g : SeedPriv C → ProbComp β)
    (hg : ∀ priv priv', PrivAgree D priv priv' → g priv = g priv') :
    ∀ (L : List (HiddenEntry C)) (priv priv' : SeedPriv C),
      (∀ k : HiddenEntry C, k.IsHidden D → k ∉ L → k.get priv = k.get priv') →
      drawHidden L priv >>= g = drawHidden L priv' >>= g
  | [], priv, priv', h => by
    simp only [drawHidden, pure_bind]
    exact hg _ _ (privAgree_iff.2 fun k hk => h k hk List.not_mem_nil)
  | k :: L, priv, priv', h => by
    simp only [drawHidden, bind_assoc]
    refine bind_congr fun x => drawHidden_bind_eq g hg L _ _ fun k' hk' hnot => ?_
    by_cases e : k' = k
    · subst e
      rw [HiddenEntry.get_set_self, HiddenEntry.get_set_self]
    · rw [HiddenEntry.get_set_of_ne e, HiddenEntry.get_set_of_ne e]
      exact h k' hk' fun hm => (List.mem_cons.1 hm).elim e hnot

/-- The draws of the cells of distinct hidden entries, read by `cachedPriv`, are fresh seeds at
these entries. -/
private theorem presampleCells_cachedPriv {D : Coalition C} (own : C.Party → Parts C) {β : Type}
    (g : SeedPriv C → ProbComp β) (hg : ∀ priv priv', PrivAgree D priv priv' → g priv = g priv')
    (hinj : ∀ k k' : HiddenEntry C, k.IsHidden D → k'.IsHidden D → k.cell own = k'.cell own →
      k = k') :
    ∀ (L : List (HiddenEntry C)) (s0 : HashSpec.QueryCache), (∀ k ∈ L, k.IsHidden D) →
      (presampleCells (L.map (HiddenEntry.cell own)) s0 >>= fun s =>
          g (cachedPriv own fun b => (s b).getD 0)) =ᵈ
        (drawHidden L (cachedPriv own fun b => (s0 b).getD 0) >>= g)
  | [], s0, _ => by simp [presampleCells, drawHidden]
  | k :: L, s0, hL => by
    have hk : k.IsHidden D := hL k List.mem_cons_self
    have step : ∀ v : HashOutput,
        (presampleCells (L.map (HiddenEntry.cell own)) (s0.cacheQuery (k.cell own) v) >>= fun s =>
          g (cachedPriv own fun b => (s b).getD 0)) =ᵈ
        (drawHidden L (k.set (Lanes4.read ⟨(digestEquiv v).toArray⟩ 0)
          (cachedPriv own fun b => (s0 b).getD 0)) >>= g) := fun v => by
      refine (presampleCells_cachedPriv own g hg hinj L _
        fun k' hk' => hL k' (List.mem_cons_of_mem _ hk')).trans ?_
      rw [drawHidden_bind_eq g hg L _ _ fun k' hk' _ => ?_]
      by_cases e : k' = k
      · subst e
        rw [cachedPriv_get, HiddenEntry.get_set_self, QueryCache.cacheQuery_self]
        rfl
      · have hne : k'.cell own ≠ k.cell own := fun h => e (hinj k' k hk' hk h)
        rw [cachedPriv_get, HiddenEntry.get_set_of_ne e, cachedPriv_get,
          QueryCache.cacheQuery_of_ne _ _ hne]
    simp only [List.map_cons, presampleCells, bind_assoc, drawHidden]
    refine (EvalDistEq.bind_right _ step).trans ?_
    have law := derivedSeed_evalDistEq.bind_left fun x =>
      drawHidden L (k.set x (cachedPriv own fun b => (s0 b).getD 0)) >>= g
    simpa only [bind_map_left, seedLaw] using law

/-- A uniform table with one cell patched by a fresh uniform value is uniform. -/
theorem uniform_update_evalDistEq {D R : Type} [Finite D] [DecidableEq D] [Finite R] [Nonempty R]
    [SampleableType R] [SampleableType (D → R)] (d : D) :
    ($ᵗ R >>= fun v => $ᵗ (D → R) >>= fun u => (pure (Function.update u d v) : ProbComp (D → R)))
      =ᵈ ($ᵗ (D → R) : ProbComp (D → R)) := by
  let : MeasurableSpace R := ⊤
  have patch := evalDist_uniformSample_patchList (D := D) (R := R) [d]
  have swap := OracleComp.evalDist_bind_bind_swap ($ᵗ R) ($ᵗ (D → R))
    fun v u => (pure (Function.update u d v) : ProbComp (D → R))
  have e : 𝒟[$ᵗ R >>= fun v => $ᵗ (D → R) >>= fun u =>
      (pure (Function.update u d v) : ProbComp (D → R))] = 𝒟[$ᵗ (D → R)] := by
    simp only [patchTable, pure_bind] at patch
    rw [swap]
    exact patch
  exact EvalDistEq.of_evalDist_eq e

/-- A uniform table of rows with one cell of one row patched by a fresh uniform value is
uniform. -/
private theorem uniform_update₂_evalDistEq {D D' R : Type} [Finite D] [DecidableEq D] [Finite D']
    [DecidableEq D'] [Finite R] [Nonempty R] [SampleableType R] [SampleableType (D' → R)]
    [SampleableType (D → D' → R)] (i : D) (j : D') :
    ($ᵗ (D → D' → R) >>= fun s => $ᵗ R >>= fun u =>
      (pure (Function.update s i (Function.update (s i) j u)) : ProbComp (D → D' → R))) =ᵈ
      ($ᵗ (D → D' → R) : ProbComp (D → D' → R)) := by
  have rows := uniform_update_evalDistEq (D := D) (R := D' → R) i
  have cells := uniform_update_evalDistEq (D := D') (R := R) j
  calc ($ᵗ (D → D' → R) >>= fun s => $ᵗ R >>= fun u =>
        (pure (Function.update s i (Function.update (s i) j u)) : ProbComp (D → D' → R)))
      =ᵈ (($ᵗ (D' → R) >>= fun r => $ᵗ (D → D' → R) >>= fun s =>
          (pure (Function.update s i r) : ProbComp (D → D' → R))) >>= fun s => $ᵗ R >>= fun u =>
          (pure (Function.update s i (Function.update (s i) j u)) : ProbComp (D → D' → R))) :=
        rows.symm.bind_left _
    _ = ($ᵗ (D' → R) >>= fun r => $ᵗ (D → D' → R) >>= fun s => $ᵗ R >>= fun u =>
          (pure (Function.update s i (Function.update r j u)) : ProbComp (D → D' → R))) := by
        simp only [bind_assoc, pure_bind, Function.update_idem, Function.update_self]
    _ =ᵈ ($ᵗ (D → D' → R) >>= fun s => $ᵗ (D' → R) >>= fun r => $ᵗ R >>= fun u =>
          (pure (Function.update s i (Function.update r j u)) : ProbComp (D → D' → R))) :=
        EvalDistEq.bind_bind_swap _ _ _
    _ =ᵈ ($ᵗ (D → D' → R) >>= fun s => $ᵗ R >>= fun u => $ᵗ (D' → R) >>= fun r =>
          (pure (Function.update s i (Function.update r j u)) : ProbComp (D → D' → R))) :=
        EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_bind_swap _ _ _
    _ = ($ᵗ (D → D' → R) >>= fun s => ($ᵗ R >>= fun u => $ᵗ (D' → R) >>= fun r =>
          (pure (Function.update r j u) : ProbComp (D' → R))) >>= fun r' =>
          (pure (Function.update s i r') : ProbComp (D → D' → R))) := by
        simp only [bind_assoc, pure_bind]
    _ =ᵈ ($ᵗ (D → D' → R) >>= fun s => $ᵗ (D' → R) >>= fun r' =>
          (pure (Function.update s i r') : ProbComp (D → D' → R))) :=
        EvalDistEq.bind_right _ fun _ => cells.bind_left _
    _ =ᵈ ($ᵗ (D' → R) >>= fun r' => $ᵗ (D → D' → R) >>= fun s =>
          (pure (Function.update s i r') : ProbComp (D → D' → R))) :=
        EvalDistEq.bind_bind_swap _ _ _
    _ =ᵈ _ := rows

/-- A uniform table of seeds with one cell patched by a fresh seed is uniform. -/
theorem seedTable_update_evalDistEq {D : Type} [Finite D] [DecidableEq D]
    [SampleableType (D → BitVec 256)] (d : D) :
    (((fun s d' => Tsig.lanes4 (s d')) <$> ($ᵗ (D → BitVec 256) : ProbComp (D → BitVec 256))) >>=
      fun f => seedLaw >>= fun x => (pure (Function.update f d x) : ProbComp (D → Seed))) =ᵈ
      ((fun s d' => Tsig.lanes4 (s d')) <$> ($ᵗ (D → BitVec 256) : ProbComp (D → BitVec 256))) := by
  have h := (uniform_update_evalDistEq (D := D) (R := BitVec 256) d).map
    fun s d' => Tsig.lanes4 (s d')
  have e : ∀ (u : D → BitVec 256) (v : BitVec 256),
      (fun d' => Tsig.lanes4 (Function.update u d v d')) =
        Function.update (fun d' => Tsig.lanes4 (u d')) d (Tsig.lanes4 v) := fun u v => by
    funext d'
    by_cases hd : d' = d
    · subst hd
      simp
    · simp [hd]
  simp only [map_bind, map_pure, e] at h
  refine EvalDistEq.trans ?_ h
  simp only [bind_map_left, seedLaw]
  exact EvalDistEq.bind_bind_swap _ _ _

/-- A uniform table of seed rows with one cell patched by a fresh seed is uniform. -/
private theorem seedTable₂_update_evalDistEq {D D' : Type} [Finite D] [DecidableEq D] [Finite D']
    [DecidableEq D'] [SampleableType (D' → BitVec 256)] [SampleableType (D → D' → BitVec 256)]
    (i : D) (j : D') :
    (((fun s i' j' => Tsig.lanes4 (s i' j')) <$>
        ($ᵗ (D → D' → BitVec 256) : ProbComp (D → D' → BitVec 256))) >>= fun f =>
      seedLaw >>= fun x =>
        (pure (Function.update f i (Function.update (f i) j x)) : ProbComp (D → D' → Seed))) =ᵈ
      ((fun s i' j' => Tsig.lanes4 (s i' j')) <$>
        ($ᵗ (D → D' → BitVec 256) : ProbComp (D → D' → BitVec 256))) := by
  have h := (uniform_update₂_evalDistEq (D := D) (D' := D') (R := BitVec 256) i j).map
    fun s i' j' => Tsig.lanes4 (s i' j')
  have e : ∀ (u : D → D' → BitVec 256) (v : BitVec 256),
      (fun i' j' => Tsig.lanes4 (Function.update u i (Function.update (u i) j v) i' j')) =
        Function.update (fun i' j' => Tsig.lanes4 (u i' j')) i
          (Function.update (fun j' => Tsig.lanes4 (u i j')) j (Tsig.lanes4 v)) := fun u v => by
    funext i' j'
    by_cases hi : i' = i
    · subst hi
      by_cases hj : j' = j
      · subst hj
        simp
      · simp [hj]
    · simp [hi]
  simp only [map_bind, map_pure, e] at h
  simpa only [bind_map_left, seedLaw] using h

private theorem samplePriv_set (k : HiddenEntry C) :
    (samplePriv >>= fun priv => seedLaw >>= fun x => (pure (k.set x priv) : ProbComp (SeedPriv C)))
      =ᵈ (samplePriv : ProbComp (SeedPriv C)) := by
  unfold samplePriv
  cases k with
  | commit i j =>
    simp only [bind_assoc, pure_bind, HiddenEntry.set]
    have swapPair : ∀ (c : C.Party → C.Party → Seed) (t : C.Term → Seed),
        (samplePairKeys (C := C) >>= fun pr => seedLaw >>= fun x =>
          (pure ⟨Function.update c i (Function.update (c i) j x), t, pr⟩ : ProbComp (SeedPriv C))) =ᵈ
        (seedLaw >>= fun x => samplePairKeys (C := C) >>= fun pr =>
          (pure ⟨Function.update c i (Function.update (c i) j x), t, pr⟩ : ProbComp (SeedPriv C))) :=
      fun c t => EvalDistEq.bind_bind_swap _ _ _
    have swapTerm : ∀ c : C.Party → C.Party → Seed,
        (sampleSeeds (C := C) >>= fun t => seedLaw >>= fun x => samplePairKeys (C := C) >>= fun pr =>
          (pure ⟨Function.update c i (Function.update (c i) j x), t, pr⟩ : ProbComp (SeedPriv C))) =ᵈ
        (seedLaw >>= fun x => sampleSeeds (C := C) >>= fun t => samplePairKeys (C := C) >>= fun pr =>
          (pure ⟨Function.update c i (Function.update (c i) j x), t, pr⟩ : ProbComp (SeedPriv C))) :=
      fun c => EvalDistEq.bind_bind_swap _ _ _
    refine (EvalDistEq.bind_right _ fun c => (EvalDistEq.bind_right _ fun t => swapPair c t).trans
      (swapTerm c)).trans ?_
    have h := (seedTable₂_update_evalDistEq (D := C.Party) (D' := C.Party) i j).bind_left
      fun c' => sampleSeeds (C := C) >>= fun t => samplePairKeys (C := C) >>= fun pr =>
        (pure ⟨c', t, pr⟩ : ProbComp (SeedPriv C))
    simpa only [bind_assoc, pure_bind] using h
  | term T =>
    simp only [bind_assoc, pure_bind, HiddenEntry.set]
    refine EvalDistEq.bind_right _ fun c => ?_
    refine (EvalDistEq.bind_right _ fun t => EvalDistEq.bind_bind_swap _ _ _).trans ?_
    have h : ((sampleSeeds (C := C) >>= fun f => seedLaw >>= fun x =>
        (pure (Function.update f T x) : ProbComp (C.Term → Seed))) >>= fun t' =>
          samplePairKeys (C := C) >>= fun pr => (pure ⟨c, t', pr⟩ : ProbComp (SeedPriv C))) =ᵈ
        (sampleSeeds (C := C) >>= fun t' =>
          samplePairKeys (C := C) >>= fun pr => (pure ⟨c, t', pr⟩ : ProbComp (SeedPriv C))) :=
      (seedTable_update_evalDistEq (D := C.Term) T).bind_left _
    simpa only [bind_assoc, pure_bind] using h
  | pair q =>
    simp only [bind_assoc, pure_bind, HiddenEntry.set]
    refine EvalDistEq.bind_right _ fun c => EvalDistEq.bind_right _ fun t => ?_
    have h : ((samplePairKeys (C := C) >>= fun f => seedLaw >>= fun x =>
        (pure (Function.update f q x) : ProbComp (C.Pair → Seed))) >>= fun pr' =>
          (pure ⟨c, t, pr'⟩ : ProbComp (SeedPriv C))) =ᵈ
        (samplePairKeys (C := C) >>= fun pr' => (pure ⟨c, t, pr'⟩ : ProbComp (SeedPriv C))) :=
      (seedTable_update_evalDistEq (D := C.Pair) q).bind_left _
    simpa only [bind_assoc, pure_bind] using h

/-- Resampling a list of entries preserves the uniform law of the private values. -/
theorem samplePriv_bind_drawHidden :
    ∀ L : List (HiddenEntry C), (samplePriv >>= drawHidden L) =ᵈ (samplePriv : ProbComp (SeedPriv C))
  | [] => by simp [drawHidden]
  | k :: L => by
    have e : samplePriv >>= drawHidden (k :: L) =
        (samplePriv >>= fun priv => seedLaw >>= fun x =>
          (pure (k.set x priv) : ProbComp (SeedPriv C))) >>= drawHidden L := by
      simp only [drawHidden, bind_assoc, pure_bind]
    rw [e]
    exact ((samplePriv_set k).bind_left _).trans (samplePriv_bind_drawHidden L)

/-- A computation that reads only the hidden entries of fresh private values reads fresh seeds
at the hidden entries, drawn one after the other. -/
private theorem samplePriv_bind_evalDistEq {D : Coalition C} {β : Type} (g : SeedPriv C → ProbComp β)
    (hg : ∀ priv priv', PrivAgree D priv priv' → g priv = g priv') (L : List (HiddenEntry C))
    (hL : ∀ k : HiddenEntry C, k.IsHidden D → k ∈ L) (priv0 : SeedPriv C) :
    (samplePriv >>= g) =ᵈ (drawHidden L priv0 >>= g) :=
  calc (samplePriv >>= g)
      =ᵈ ((samplePriv >>= drawHidden L) >>= g) := (samplePriv_bind_drawHidden L).symm.bind_left g
    _ = (samplePriv >>= fun _ => drawHidden L priv0 >>= g) := by
        rw [bind_assoc]
        exact bind_congr fun priv =>
          drawHidden_bind_eq g hg L priv priv0 fun k hk hn => absurd (hL k hk) hn
    _ =ᵈ (drawHidden L priv0 >>= g) := EvalDistEq.bind_const _ _

/-- The draws of distinct hidden cells give fresh private values. -/
theorem presampledPrivLaw : PresampledPrivLaw C := by
  intro D own hnodup s0 β g hg
  have hcells : ((hiddenEntries D).map (HiddenEntry.cell own)).Nodup := by
    rw [← idealHiddenCells_eq_map]
    exact hnodup
  have hinj : ∀ k k' : HiddenEntry C, k.IsHidden D → k'.IsHidden D → k.cell own = k'.cell own →
      k = k' := fun k k' hk hk' e =>
    List.inj_on_of_nodup_map hcells (mem_hiddenEntries.2 hk) (mem_hiddenEntries.2 hk') e
  rw [List.dedup_eq_self.2 hnodup, idealHiddenCells_eq_map]
  exact (presampleCells_cachedPriv own g hg hinj (hiddenEntries D) s0
    fun k hk => mem_hiddenEntries.1 hk).trans
      (samplePriv_bind_evalDistEq g hg _ (fun k hk => mem_hiddenEntries.2 hk) _).symm

end ThresholdLeanXmss.Dkg.SeedGeneration
