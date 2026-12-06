module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.EchoComparison
public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.TableLogged

/-!
# Hidden term inputs at the commit round

A hidden term has the same derive input at every holder.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Echo

section

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable
variable {C : Committee}

private def coordinate (x : HashInput) (ts : List C.Term) (T : C.Term) : Seed :=
  if h : ∃ L : List Seed, sharedKeysBytes .seedGen L = x then
    h.choose.getD (ts.idxOf T) zeroSeed else zeroSeed

private theorem coordinate_eq (v : C.Party → C.Party → Parts C) (i j : C.Party)
    (c : HashSpec.QueryCache) {x : HashInput} (he : input c v i j = x) {T : C.Term}
    (hT : T ∈ sharedTerms i j) : termSeed c v i T = coordinate x (sharedTerms i j) T := by
  have hx : ∃ L, sharedKeysBytes .seedGen L = x := ⟨_, he⟩
  rw [coordinate, dite_eq_left hx]
  rw [← (sharedKeysBytes_inj (he.trans hx.choose_spec.symm)).2, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_idxOf hT]
  rfl

private theorem markers_eq_le (v : C.Party → C.Party → Parts C) (i : C.Party) (g : C.Term → Seed) :
    ∀ (M : List C.Term) (s : HashSpec.QueryCache), (M.map (termInput v i)).Nodup →
      Pr{let c ← presampleCells (M.map (termInput v i)) s}[∀ T ∈ M, termSeed c v i T = g T] ≤
        unitError ^ M.length
  | [], _, _ => by simp [presampleCells]
  | a :: M, s, hd => by
    obtain ⟨ha, hM⟩ := List.nodup_cons.1 hd
    simp only [List.map_cons, presampleCells, List.length_cons, pow_succ']
    refine (prEvent_bind_le_prEvent_mul_of_forall_le_of_support _ _
      (fun y => seedOfOutput y = g a) _ (ε := unitError ^ M.length) (fun y _ _ => ?_)
      (fun y _ hy => ?_)).trans (mul_le_mul' (coupleOpen_prEvent_seedOfOutput_le _) le_rfl)
    · refine (prEvent_mono _ _ _ (fun c hc T hT => hc T (List.mem_cons_of_mem _ hT))).trans
        (markers_eq_le v i g M _ hM)
    · refine prEvent_eq_zero_of_forall_mem_support _ _ fun c hc he => hy ?_
      have h := he a List.mem_cons_self
      simpa [termSeed, presampleCells_keeps _ _ _ hc _ ha] using h

/-- With distinct empty derivation cells, a hit requires a fresh digest match or a cached
shared-key cell that guesses every designated seed. -/
theorem compareOpenings_le (v : C.Party → C.Party → Parts C) (i j : C.Party) (w : World HashSpec C)
    (M : List C.Term) (hm : ∀ T ∈ M, T ∈ sharedTerms i j) (hd : (M.map (termInput v i)).Nodup)
    (hf : ∀ T ∈ M, w.1 (termInput v i T) = none) (old : List HashInput)
    (hlog : ∀ L, (w.1 (sharedKeysBytes .seedGen L)).isSome → sharedKeysBytes .seedGen L ∈ old) :
    Pr{let b ← law (compareOpenings v i j) w}[b = true] ≤ old.length * unitError ^ M.length + unitError := by
  let xs := M.map (termInput v i)
  have hx : ∀ x ∈ xs, w.1 x = none := by
    intro x hx
    obtain ⟨T, ht, rfl⟩ := List.mem_map.1 hx
    exact hf T ht
  rw [presample_law _ _ xs hd hx]
  let guess := fun (x : HashInput) (c : HashSpec.QueryCache) =>
    ∀ T ∈ M, termSeed c v i T = coordinate x (sharedTerms i j) T
  refine (prEvent_bind_le_prEvent_add_of_support _ _
    (fun c => ∃ x ∈ old.toFinset, guess x c) _ (ε := unitError) fun s hs hg => ?_).trans
      (add_le_add ?_ le_rfl)
  · apply compareOpenings_le_of_new
    intro c hle L heq
    have hnot : sharedKeysBytes .seedGen L ∉ xs := by
      rintro h
      obtain ⟨T, -, he⟩ := List.mem_map.1 h
      exact derive_ne_shared _ _ _ he
    change s _ = none
    rw [presampleCells_keeps _ _ _ hs _ hnot]
    apply Option.not_isSome_iff_eq_none.1
    intro hsome
    refine hg ⟨_, List.mem_toFinset.2 (hlog L hsome), fun T ht => ?_⟩
    have hf' := presampleCells_filled _ _ _ hs (termInput v i T) (Or.inl (List.mem_map_of_mem ht))
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (Option.isSome_iff_ne_none.2 hf')
    have e := coordinate_eq v i j c heq (hm T ht)
    simpa only [termSeed, hy, hle hy] using e
  · refine (prEvent_exists_finset_le_card_mul old.toFinset _ guess (fun x _ =>
      markers_eq_le v i _ M w.1 hd)).trans ?_
    gcongr
    exact_mod_cast List.toFinset_card_le old

end

section

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal
attribute [local instance] Classical.propDecidable

variable {C : Committee} {E : Type} (D : Coalition C)

/-- The derivation input built from the holders' own parts for a term. -/
def ownInput (own : C.Party → Parts C) (T : C.Term) : HashInput :=
  deriveBytes .seedGen .term ((C.parties.filter (· ∈ C.holders T)).map fun j => (own j).term T)

/-- Every holder uses the same honest parts to derive a hidden term. -/
theorem hidden_input {T : C.Term} (h : ¬ KnownTo D.1 T) (V : C.Party → C.Party → Parts C)
    (own : C.Party → Parts C) (i : C.Party) :
    termInput (mixView D V own) i T = ownInput own T := by
  unfold termInput ownInput
  congr 1
  refine List.map_congr_left fun j hj => ?_
  have hn : j ∉ D.1 := fun hD => h ⟨j, hD, of_decide_eq_true (List.mem_filter.1 hj).2⟩
  simp only [mixView, hn, ite_false]

/-- **Logged hidden input**. The log contains a call at a hidden term's derivation input. -/
def Old (own : C.Party → Parts C) (log : List (HashInput × HashOutput)) : Prop :=
  ∃ e ∈ log, e.1 ∈ hiddenTerms D own

/-- For each log entry and hidden term, matching its input requires guessing the independent
parts of all its holders. -/
theorem old_le (log : List (HashInput × HashOutput)) :
    Pr{let own ← allParts (C := C)}[Old D own log] ≤
      log.length * (termCount C * unitError ^ C.t) := by
  let a : C.Party → Parts C := fun _ => ⟨zeroSeed, fun _ => zeroSeed, fun _ => zeroSeed⟩
  have eq : ∀ own : C.Party → Parts C, hiddenTerms D (mixParts D a own) = hiddenTerms D own := by
    intro own
    unfold hiddenTerms
    apply List.map_congr_left
    intro T hT
    have h : ¬ KnownTo D.1 T := of_decide_eq_true (List.mem_filter.1 hT).2
    congr 1
    exact List.map_congr_left fun j _ => mixParts_term D a own j h
  refine (prEvent_mono _ _ (fun own => ∃ x ∈ (log.map Prod.fst).toFinset,
    x ∈ hiddenTerms D own) (fun own ⟨e, he, h⟩ => ⟨_, List.mem_toFinset.2
      (List.mem_map_of_mem he), h⟩)).trans ?_
  refine (prEvent_exists_finset_le_card_mul _ _ _ (ε := termCount C * unitError ^ C.t) (fun x _ => ?_)).trans ?_
  · simpa only [eq] using prEvent_mem_hiddenTerms_le_pow D x a
  · gcongr
    exact_mod_cast (List.toFinset_card_le _).trans (List.length_map _).le

/-- **Alias of a hidden input**. A different term has the same derivation input as a hidden
term. -/
def Alias (own : C.Party → Parts C) (V : C.Party → C.Party → Parts C) : Prop :=
  ∃ T U : C.Term, T ≠ U ∧ ¬ KnownTo D.1 T ∧ ∃ j, ownInput own T = termInput (mixView D V own) j U

private theorem alias_one (V : C.Party → C.Party → Parts C) {T U : C.Term} (hd : T ≠ U)
    (j : C.Party) (ht : 2 ≤ C.t) :
    Pr{let own ← allParts (C := C)}[ownInput own T = termInput (mixView D V own) j U] ≤
      unitError ^ 2 := by
  obtain ⟨i, k, rest, e⟩ := exists_two_of_le_length ((length_holderList T).symm ▸ ht)
  obtain ⟨i', k', rest', e'⟩ := exists_two_of_le_length ((length_holderList U).symm ▸ ht)
  have hik : i ≠ k := by
    have hnd : (C.parties.filter (· ∈ C.holders T)).Nodup := (List.nodup_finRange C.n).filter _
    rw [e] at hnd
    exact fun h => (List.nodup_cons.1 hnd).1 (h ▸ List.mem_cons_self)
  let y := fun (b : C.Party) (own : C.Party → Parts C) => (mixView D V own j b).term U
  have keep (b a : C.Party) (own : C.Party → Parts C) (v : Seed) :
      y b (Function.update own a (setTermPart (own a) T v)) = y b own := by
    unfold y mixView
    split_ifs
    · rfl
    · exact term_update_setTermPart own a b hd.symm v
  refine (prEvent_mono _ _ (fun own => (own i).term T = y i' own ∧ (own k).term T = y k' own)
    (fun own h => ?_)).trans ?_
  · have he := (ThresholdLeanXmss.Dkg.SeedGeneration.deriveBytes_inj h).2
    change (List.map (fun m => (own m).term T) _) = List.map (fun m => y m own) _ at he
    rw [e, e'] at he
    simp only [List.map_cons, List.cons.injEq] at he
    exact ⟨he.1, he.2.1⟩
  · rw [pow_two]
    exact prEvent_allParts_set₂_eq_le i k hik (fun c v => setTermPart c T v)
      (fun c v => setTermPart c T v) (sampleParts_setTerm T) (sampleParts_setTerm T)
      (fun c => c.term T) (fun c => c.term T) (fun c v => by simp [setTermPart])
      (fun c v => by simp [setTermPart]) (y i') (y k')
      (fun own v => ⟨keep i' i own v, keep i' k own v⟩)
      (fun own v => ⟨keep k' i own v, keep k' k own v⟩)

/-- When terms have at least two holders, an alias requires two independent seed matches. -/
theorem alias_le (V : C.Party → C.Party → Parts C) (ht : 2 ≤ C.t) :
    Pr{let own ← allParts (C := C)}[Alias D own V] ≤
      ((termCount C * termCount C * C.n : ℕ) : ℝ≥0∞) * unitError ^ 2 := by
  let P := fun (p : C.Term × C.Term × C.Party) (own : C.Party → Parts C) =>
    p.1 ≠ p.2.1 ∧ ownInput own p.1 = termInput (mixView D V own) p.2.2 p.2.1
  refine (prEvent_mono _ _ (fun own => ∃ p, P p own) (fun own ⟨T, U, hd, _, j, he⟩ =>
    ⟨(T, U, j), hd, he⟩)).trans ?_
  refine (prEvent_exists_le_card_mul _ P (ε := unitError ^ 2) (fun p => ?_)).trans_eq ?_
  · by_cases h : p.1 = p.2.1
    · simp [P, h]
    · exact (prEvent_mono _ _ _ (fun own (h' : P p own) => h'.2)).trans (alias_one D V h p.2.2 ht)
  · simp only [Fintype.card_prod, Fintype.card_fin, card_term_eq, Nat.mul_assoc]

end

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Echo

end
