module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.CompleteNear
public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.SeedPhaseIdealDistinct

/-!
# The keys of the honest seed generation against the keys of the dealer

With the parts drawn first and the derivation cells of these parts drawn next, the honest keys are a
function of the drawn answers.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.SufCma (runIn)
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.Hash.Keccak (digestEquiv Lanes4)
open OracleComp OracleSpec ENNReal

variable {C : Committee} {E : Type}

/-! ## The derivation cells and the keys that they give -/

/-- The derivation cell of the parameter of the parts `own`. -/
def paramCell (own : C.Party → Parts C) : HashInput :=
  deriveBytes .seedGen .parameter (C.parties.map fun j => (own j).parameter)

/-- The entries of the seeds and of the pair keys. -/
def keyEntries : List (HiddenEntry C) :=
  C.terms.map HiddenEntry.term ++ (Finset.univ : Finset C.Pair).toList.map HiddenEntry.pair

/-- The parts determine derivation cells for the public parameter, each term and each pair. -/
def keyCells (own : C.Party → Parts C) : List HashInput :=
  paramCell own :: keyEntries.map (HiddenEntry.cell own)

/-- The keys of each operator from a parameter, the seeds and the pair keys, as
`Tsig.Dealer.keys`. -/
def keysFrom (publicParam : PublicParam) (seeds : C.Term → Seed) (pairs : C.Pair → Seed) :
    C.Party → Option (Tsig.Keys C) :=
  fun i => some ((⟨publicParam, seeds, pairs, zeroTop⟩ : Tsig.Dealer C).keys i)

/-- The keys that the answers `v0` at the derivation cells of the parts `own` give. -/
def keysAt (own : C.Party → Parts C) (v0 : HashInput → HashOutput) :
    C.Party → Option (Tsig.Keys C) :=
  keysFrom (halfOf 0 (Lanes4.read ⟨(digestEquiv (v0 (paramCell own))).toArray⟩ 0))
    (cachedPriv own v0).term (cachedPriv own v0).pair

/-- Each derivation cell is a cell of the seed generation. -/
private theorem seedGenCell_of_mem_keyCells {own : C.Party → Parts C} {b : HashInput}
    (h : b ∈ keyCells own) : SeedGenCell C b := by
  simp only [keyCells, keyEntries, List.mem_cons, List.map_append, List.map_map, List.mem_append,
    List.mem_map] at h
  rcases h with rfl | ⟨T, -, rfl⟩ | ⟨p, -, rfl⟩
  · exact Or.inr (Or.inl ⟨.parameter, _, rfl⟩)
  · exact Or.inr (Or.inl ⟨.term, _, rfl⟩)
  · exact Or.inr (Or.inl ⟨.pair, _, rfl⟩)

/-! ## The honest keys with the derivation cells filled -/

section Filled

attribute [local instance] Set.monad

/-- With honest reveals, the view of operator `x` has the pair part of `a` for `b` when `a` or `b`
is `x`. -/
private theorem viewOf_pair (own : C.Party → Parts C) (inbox : C.Party → Mail C E)
    (rev : ∀ x j, j ≠ x → Msg.hashesOf (inbox x j) = revealTo .seedGen (own j) j x)
    {x a b : C.Party} (h : a = x ∨ b = x) :
    (viewOf x (own x) (inbox x) a).pair b = (own a).pair b := by
  by_cases e : a = x
  · subst e
    simp only [viewOf, ↓reduceIte]
  · obtain rfl := h.resolve_left e
    simp only [viewOf, e, ↓reduceIte, rev b a e]
    exact readReveal_pair (own a) b a b

/-- One end of the pair of `x` and `j` is `x`. -/
private theorem pairOf_mem (x j : C.Party) (h : x ≠ j) :
    ((C.pairOf x j h).1.1 = x ∨ (C.pairOf x j h).1.2 = x) := by
  unfold Committee.pairOf
  split_ifs <;> simp

variable (aes : Aes)

/-- If the cache answers every derivation query for the drawn parts, honest seed generation
returns the keys from those answers on every path. -/
private theorem seedGenWith_keys (own : C.Party → Parts C)
    (state : (honestNet : NetAdversary (StreamWorld HashSpec C) C E).State) (w : World HashSpec C)
    (filled : ∀ b ∈ keyCells own, w.1 b ≠ none) z
    (hz : z ∈ support ((simulateQ worldImpl (executePhase publicRoles noCoalition
      (honestNet : NetAdversary (StreamWorld HashSpec C) C E) setupRounds state fun i =>
        (seedGenWith (hiddenHash (romHash C aes) noCoalition) i (own i) :
          PartyM (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C)))).run w)) :
    z.1.2 = keysAt own fun b => (w.1 b).getD 0 := by
  have hle : w.1 ≤ z.2.1 := (run_support_le _ w z hz).1
  have hc := run_cacheAnswer _ w z hz z.2.1 le_rfl
  rw [ThresholdLeanXmss.Dkg.simulateQ_executePhase] at hc
  obtain ⟨own', inbox, k, shared, hQ, der, rev, hout⟩ := executePhase_seedGen_liveOf aes z.2.1
    (fun x o => o = own x) _ (fun x step hs => by
      obtain ⟨cs, h⟩ := seedGenWith_liveCommit aes noCoalition z.2.1 x (own x) step hs
      exact ⟨own x, cs, h, rfl⟩) _ state z.1 hc
  obtain rfl : own' = own := funext hQ
  -- The final cache has the answers of `w` at the derivation cells.
  have read : ∀ b ∈ keyCells own', ∀ v, z.2.1 b = some v → (w.1 b).getD 0 = v := by
    intro b hb v hv
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 (filled b hb)
    rw [hle hu] at hv
    rw [hu, ← Option.some.inj hv]
    rfl
  funext x
  rw [hout x]
  simp only [keysAt, keysFrom, Tsig.Dealer.keys, keysOf, Option.some.injEq]
  have shaped := derivedShaped_cached aes noCoalition z.2.1 _ _ (der x).1
  congr 1
  · obtain ⟨v, hv, e⟩ := parameter_cached aes noCoalition z.2.1 _ _ (der x).1
    have hcell : (C.parties.map fun j => (viewOf x (own' x) (inbox x) j).parameter) =
        C.parties.map fun j => (own' j).parameter :=
      List.map_congr_left fun y _ => viewOf_parameter own' inbox rev x y
    rw [hcell] at hv
    rw [← e, read _ List.mem_cons_self v hv]
  · funext T
    by_cases hT : x ∈ C.holders T
    · obtain ⟨v, hv, e⟩ := term_cached aes noCoalition z.2.1 _ _ (der x).1 hT
      have hcell : ((C.parties.filter (· ∈ C.holders T)).map fun j =>
          (viewOf x (own' x) (inbox x) j).term T) =
          (C.parties.filter (· ∈ C.holders T)).map fun j => (own' j).term T :=
        List.map_congr_left fun y hy =>
          viewOf_term own' inbox rev hT (by simpa using (List.mem_filter.1 hy).2)
      rw [hcell] at hv
      have mem : HiddenEntry.cell own' (.term T) ∈ keyCells own' := by
        simp [keyCells, keyEntries, Committee.terms]
      simp only [hT, ↓reduceIte]
      rw [← e, ← read _ mem _ hv]
      rfl
    · simp only [hT, ↓reduceIte]
      exact shaped.1 T hT
  · funext j
    by_cases hj : j = x
    · subst hj
      simp only [↓reduceDIte]
      exact shaped.2
    · obtain ⟨v, hv, e⟩ := pair_cached aes noCoalition z.2.1 _ _ (der x).1 j hj
      set p := C.pairOf x j (Ne.symm hj)
      have hp := pairOf_mem x j (Ne.symm hj)
      have hcell : [(viewOf x (own' x) (inbox x) p.1.1).pair p.1.2,
          (viewOf x (own' x) (inbox x) p.1.2).pair p.1.1] =
          [(own' p.1.1).pair p.1.2, (own' p.1.2).pair p.1.1] := by
        rw [viewOf_pair own' inbox rev hp, viewOf_pair own' inbox rev hp.symm]
      rw [hcell] at hv
      have mem : HiddenEntry.cell own' (.pair p) ∈ keyCells own' := by
        simp [keyCells, keyEntries]
      simp only [hj, ↓reduceDIte]
      rw [← e, ← read _ mem _ hv]
      rfl

end Filled

/-! ## The honest keys as a function of drawn answers -/

section Drawn

variable (aes : Aes) (Th : HashInput → HashOutput)

/-- A map that is constant on the support is the constant. -/
private theorem map_evalDistEq_pure_of_support {α β : Type} (mx : ProbComp α) (f : α → β) (b : β)
    (h : ∀ a ∈ support mx, f a = b) : f <$> mx =ᵈ (pure b : ProbComp β) := by
  rw [map_eq_bind_pure_comp]
  refine (EvalDistEq.bind_congr_of_support mx (g := fun _ => pure b) fun a ha => ?_).trans
    (EvalDistEq.bind_const _ _)
  rw [Function.comp_apply, h a ha]

/-- The three rounds of the seed generation with the parts drawn first. -/
private theorem run_executePhase_seedGen_eager (D : Coalition C) (A : NetAdversary (StreamWorld HashSpec C) C E)
    (fuel : ℕ) (state : A.State) (hash : Hash C (OracleComp (unifSpec + StreamWorld HashSpec C)))
    (w : World HashSpec C) :
    (simulateQ worldImpl (executePhase publicRoles D A fuel state fun i =>
        (seedGen hash i : PartyM (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C)))).run w =ᵈ
      (allParts >>= fun own => (simulateQ worldImpl (executePhase publicRoles D A fuel state fun i =>
        (seedGenWith hash i (own i) : PartyM (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C)))).run
          w) := by
  have first : ∀ w : World HashSpec C, (simulateQ worldImpl (startSteps publicRoles D fun i =>
      (seedGen hash i : PartyM (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C)))).run w =ᵈ
      (simulateQ worldImpl (liftComp allParts _ >>= fun own => startSteps publicRoles D fun i =>
        (seedGenWith hash i (own i) : PartyM (StreamWorld HashSpec C) C E RealSpec _))).run w := by
    intro w
    simp only [startSteps, publicRoles, seedGen, advance_localStep_bind]
    exact run_sequenceFin_coins (fun i => i ∈ D.1) (fun _ => sampleParts) (fun _ => pure (.done none))
      (fun i own => advance (seedGenWith (E := E) hash i own).run) w
  unfold executePhase
  refine (run_bind_congr_left first _ w).trans ?_
  simp only [bind_assoc, simulateQ_bind, StateT.run_bind, run_liftComp_coins, bind_map_left]
  exact EvalDistEq.rfl

/-- Honest keys have the law of drawing the seed parts, sampling their derivation cells and
forming the keys from the answers. -/
theorem honestSeedKeys_evalDistEq :
    honestSeedKeys (C := C) E aes Th =ᵈ (allParts (C := C) >>= fun own =>
      presampleCells (keyCells own).dedup (baseCache Th) >>= fun s =>
        (pure (keysAt own fun b => (s b).getD 0) : ProbComp _)) := by
  let net : NetAdversary (StreamWorld HashSpec C) C E := honestNet
  let X := fun own : C.Party → Parts C => executePhase publicRoles noCoalition net setupRounds ()
    fun i => (seedGenWith (hiddenHash (romHash C aes) noCoalition) i (own i) :
      PartyM (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C))
  have eager := (run_executePhase_seedGen_eager (E := E) noCoalition net setupRounds ()
    (hiddenHash (romHash C aes) noCoalition) ((baseCache Th, ∅) : World HashSpec C)).map
      fun r => r.1.2
  have cells : ∀ own, (fun r => r.1.2) <$> (simulateQ worldImpl (X own)).run
      ((baseCache Th, ∅) : World HashSpec C) =ᵈ
      (presampleCells (keyCells own).dedup (baseCache Th) >>= fun s =>
        (pure (keysAt own fun b => (s b).getD 0) : ProbComp _)) := by
    intro own
    have pre := (worldImpl_presample_cells (X own) (keyCells own).dedup (List.nodup_dedup _)
      (baseCache Th) ∅ fun b hb =>
        baseCache_seedGenCell Th (seedGenCell_of_mem_keyCells (List.mem_dedup.1 hb))).map
          fun r => r.1.2
    simp only [Functor.map_map, map_bind] at pre
    refine pre.trans (EvalDistEq.bind_congr_of_support _ fun s hs => ?_)
    refine map_evalDistEq_pure_of_support _ _ _ fun z hz => seedGenWith_keys (E := E) aes own ()
      (s, ∅) (fun b hb => presampleCells_filled _ _ s hs b (Or.inl (List.mem_dedup.2 hb))) z hz
  unfold honestSeedKeys law
  rw [StateT.run'_eq, Functor.map_map]
  refine eager.trans ?_
  rw [map_bind]
  exact EvalDistEq.bind_right _ cells

end Drawn

/-! ## Fresh answers at distinct cells give fresh keys -/

section Fresh

/-- `drawHidden_bind_eq` for the entries of a predicate `P`. -/
private theorem drawHidden_bind_eq_on (P : HiddenEntry C → Prop) {β : Type} (g : SeedPriv C → ProbComp β)
    (hg : ∀ priv priv', (∀ k, P k → k.get priv = k.get priv') → g priv = g priv') :
    ∀ (L : List (HiddenEntry C)) (priv priv' : SeedPriv C),
      (∀ k : HiddenEntry C, P k → k ∉ L → k.get priv = k.get priv') →
      drawHidden L priv >>= g = drawHidden L priv' >>= g
  | [], priv, priv', h => by
    simp only [drawHidden, pure_bind]
    exact hg _ _ fun k hk => h k hk List.not_mem_nil
  | k :: L, priv, priv', h => by
    simp only [drawHidden, bind_assoc]
    refine bind_congr fun x => drawHidden_bind_eq_on P g hg L _ _ fun k' hk' hnot => ?_
    by_cases e : k' = k
    · subst e
      rw [HiddenEntry.get_set_self, HiddenEntry.get_set_self]
    · rw [HiddenEntry.get_set_of_ne e, HiddenEntry.get_set_of_ne e]
      exact h k' hk' fun hm => (List.mem_cons.1 hm).elim e hnot

/-- `presampleCells_cachedPriv` for the entries of a predicate `P`. -/
private theorem presampleCells_cachedPriv_on (P : HiddenEntry C → Prop) (own : C.Party → Parts C)
    {β : Type} (g : SeedPriv C → ProbComp β)
    (hg : ∀ priv priv', (∀ k, P k → k.get priv = k.get priv') → g priv = g priv')
    (hinj : ∀ k k' : HiddenEntry C, P k → P k' → k.cell own = k'.cell own → k = k') :
    ∀ (L : List (HiddenEntry C)) (s0 : HashSpec.QueryCache), (∀ k ∈ L, P k) →
      (presampleCells (L.map (HiddenEntry.cell own)) s0 >>= fun s =>
          g (cachedPriv own fun b => (s b).getD 0)) =ᵈ
        (drawHidden L (cachedPriv own fun b => (s0 b).getD 0) >>= g)
  | [], s0, _ => by simp [presampleCells, drawHidden]
  | k :: L, s0, hL => by
    have hk : P k := hL k List.mem_cons_self
    have step : ∀ v : HashOutput,
        (presampleCells (L.map (HiddenEntry.cell own)) (s0.cacheQuery (k.cell own) v) >>= fun s =>
          g (cachedPriv own fun b => (s b).getD 0)) =ᵈ
        (drawHidden L (k.set (Lanes4.read ⟨(digestEquiv v).toArray⟩ 0)
          (cachedPriv own fun b => (s0 b).getD 0)) >>= g) := fun v => by
      refine (presampleCells_cachedPriv_on P own g hg hinj L _
        fun k' hk' => hL k' (List.mem_cons_of_mem _ hk')).trans ?_
      rw [drawHidden_bind_eq_on P g hg L _ _ fun k' hk' _ => ?_]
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

/-- `samplePriv_bind_evalDistEq` for the entries of a predicate `P`. -/
private theorem samplePriv_bind_evalDistEq_on (P : HiddenEntry C → Prop) {β : Type}
    (g : SeedPriv C → ProbComp β)
    (hg : ∀ priv priv', (∀ k, P k → k.get priv = k.get priv') → g priv = g priv')
    (L : List (HiddenEntry C)) (hL : ∀ k : HiddenEntry C, P k → k ∈ L) (priv0 : SeedPriv C) :
    (samplePriv >>= g) =ᵈ (drawHidden L priv0 >>= g) :=
  calc (samplePriv >>= g)
      =ᵈ ((samplePriv >>= drawHidden L) >>= g) := (samplePriv_bind_drawHidden L).symm.bind_left g
    _ = (samplePriv >>= fun _ => drawHidden L priv0 >>= g) := by
        rw [bind_assoc]
        exact bind_congr fun priv =>
          drawHidden_bind_eq_on P g hg L priv priv0 fun k hk hn => absurd (hL k hk) hn
    _ =ᵈ (drawHidden L priv0 >>= g) := EvalDistEq.bind_const _ _

/-- After the draws of the cells `xs`, each cell outside `xs` keeps its value. -/
theorem presampleCells_keeps : ∀ (xs : List HashInput) (s s' : HashSpec.QueryCache),
    s' ∈ support (presampleCells xs s) → ∀ b, b ∉ xs → s' b = s b
  | [], s, s', h, b, _ => by
    simp only [presampleCells, support_pure, Set.mem_singleton_iff] at h
    rw [h]
  | y :: xs, s, s', h, b, hb => by
    simp only [presampleCells, support_bind, Set.mem_iUnion] at h
    obtain ⟨v, -, h⟩ := h
    rw [presampleCells_keeps xs _ s' h b fun hm => hb (List.mem_cons_of_mem _ hm),
      QueryCache.cacheQuery_of_ne _ _ fun e => hb (by rw [e]; exact List.mem_cons_self)]

/-- The keys of a fresh answer at the parameter cell and of fresh private values. -/
def freshKeys : ProbComp (C.Party → Option (Tsig.Keys C)) :=
  ($ᵗ HashOutput : ProbComp HashOutput) >>= fun v => samplePriv (C := C) >>= fun priv =>
    pure (keysFrom (halfOf 0 (Lanes4.read ⟨(digestEquiv v).toArray⟩ 0)) priv.term priv.pair)

/-- When the term and pair derivation cells are pairwise distinct, the resulting keys have the law
of `freshKeys`. -/
theorem keysAt_evalDistEq (own : C.Party → Parts C)
    (good : (keyEntries.map (HiddenEntry.cell own)).Nodup) (s0 : HashSpec.QueryCache) :
    (presampleCells (keyCells own).dedup s0 >>= fun s =>
      (pure (keysAt own fun b => (s b).getD 0) : ProbComp _)) =ᵈ freshKeys (C := C) := by
  have hparam : paramCell own ∉ keyEntries.map (HiddenEntry.cell own) := by
    simp only [keyEntries, List.map_append, List.map_map, List.mem_append, List.mem_map]
    rintro (⟨T, -, e⟩ | ⟨p, -, e⟩)
    · exact absurd (deriveBytes_inj e).1 (by decide)
    · exact absurd (deriveBytes_inj e).1 (by decide)
  have hinj : ∀ k k' : HiddenEntry C, k ∈ keyEntries → k' ∈ keyEntries →
      k.cell own = k'.cell own → k = k' := fun k k' hk hk' e =>
    List.inj_on_of_nodup_map good hk hk' e
  let g := fun (v : HashOutput) (priv : SeedPriv C) =>
    (pure (keysFrom (halfOf 0 (Lanes4.read ⟨(digestEquiv v).toArray⟩ 0)) priv.term priv.pair) :
      ProbComp (C.Party → Option (Tsig.Keys C)))
  have hg : ∀ v priv priv', (∀ k, k ∈ keyEntries → k.get priv = k.get priv') → g v priv = g v priv' := by
    intro v priv priv' h
    have ht : priv.term = priv'.term := funext fun T =>
      h (.term T) (by simp [keyEntries, Committee.terms])
    have hp : priv.pair = priv'.pair := funext fun p => h (.pair p) (by simp [keyEntries])
    simp only [g, ht, hp]
  rw [List.dedup_eq_self.2 (show (keyCells own).Nodup from List.nodup_cons.2 ⟨hparam, good⟩)]
  simp only [keyCells, presampleCells, bind_assoc, freshKeys]
  refine EvalDistEq.bind_right _ fun v => ?_
  have keep : ∀ s ∈ support (presampleCells (keyEntries.map (HiddenEntry.cell own))
      (s0.cacheQuery (paramCell own) v)),
      (pure (keysAt own fun b => (s b).getD 0) : ProbComp _) =
        g v (cachedPriv own fun b => (s b).getD 0) := by
    intro s hs
    simp only [keysAt, g, presampleCells_keeps _ _ s hs _ hparam, QueryCache.cacheQuery_self]
    rfl
  refine (EvalDistEq.bind_congr_of_support _ fun s hs => by rw [keep s hs]).trans ?_
  exact (presampleCells_cachedPriv_on (· ∈ keyEntries) own (g v) (hg v) hinj keyEntries _
    fun k hk => hk).trans
      (samplePriv_bind_evalDistEq_on (· ∈ keyEntries) (g v) (hg v) keyEntries (fun k hk => hk) _).symm

end Fresh

/-! ## Fresh keys are the keys of the dealer -/

section Dealer

/-- The first half of a fresh seed is a fresh parameter. -/
private theorem halfOf_lanes4_evalDistEq :
    (fun b : BitVec 256 => halfOf 0 (Tsig.lanes4 b)) <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256)) =ᵈ
      Tsig.lanes2 <$> ($ᵗ BitVec 128 : ProbComp (BitVec 128)) := by
  have e : (fun b : BitVec 256 => halfOf 0 (Tsig.lanes4 b)) =
      fun b => HashSig.ofDigestLanes (HashSig.truncateHash b) :=
    funext fun b => HashSig.first_lanes_ofOutputLanes b
  rw [e, ← Functor.map_map]
  exact HashSig.evalDist_truncate_uniformHashOutput.map _

/-- The dealer samples its parameter, term seeds and pair keys independently of the byte table. -/
theorem runIn_dealerDraws (Th : HashInput → HashOutput) :
    runIn (lazyFrom (baseCache Th)) (dealerDraws (C := C)) =
      (($ᵗ BitVec 128 : ProbComp _) >>= fun a => ($ᵗ (C.Term → BitVec 256) : ProbComp _) >>= fun b =>
        ($ᵗ (C.Pair → BitVec 256) : ProbComp _) >>= fun d => pure (a, b, d)) := by
  have lift : dealerDraws (C := C) = liftM (($ᵗ BitVec 128 : ProbComp _) >>= fun a =>
      ($ᵗ (C.Term → BitVec 256) : ProbComp _) >>= fun b =>
        ($ᵗ (C.Pair → BitVec 256) : ProbComp _) >>= fun d => pure (a, b, d)) := by
    simp only [dealerDraws, ← liftComp_eq_liftM, liftComp_bind, liftComp_pure]
  rw [lift]
  simp only [runIn, lazyFrom, pure_bind, StateT.run'_eq]
  change (fun x : _ × HashSpec.QueryCache => x.1) <$>
    (simulateQ (unifFwdImpl HashSpec + HashSpec.randomOracle)
      (liftM _ : OracleComp (unifSpec + HashSpec) _)).run (baseCache Th) = _
  rw [roSim.run_liftM, Functor.map_map]
  exact id_map _

/-- **Fresh keys are the keys of the dealer.** -/
private theorem freshKeys_evalDistEq (Th : HashInput → HashOutput) :
    freshKeys (C := C) =ᵈ dealerSeedKeys (C := C) Th := by
  let K := fun (P : PublicParam) => sampleSeeds (C := C) >>= fun t => samplePairKeys (C := C) >>=
    fun pr => (pure (keysFrom P t pr) : ProbComp (C.Party → Option (Tsig.Keys C)))
  have dropCommit : ∀ P, (samplePriv (C := C) >>= fun priv =>
      (pure (keysFrom P priv.term priv.pair) : ProbComp _)) =ᵈ K P := by
    intro P
    simp only [samplePriv, bind_assoc, pure_bind, bind_map_left, K]
    exact EvalDistEq.bind_const _ _
  have half : halfOf 0 <$> (Tsig.lanes4 <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))) =ᵈ
      Tsig.lanes2 <$> ($ᵗ BitVec 128 : ProbComp (BitVec 128)) := by
    rw [Functor.map_map]
    exact halfOf_lanes4_evalDistEq
  have param := ((derivedSeed_evalDistEq.map (halfOf 0)).trans half).bind_left K
  refine (EvalDistEq.bind_right _ fun v => dropCommit _).trans ?_
  rw [Functor.map_map, bind_map_left, bind_map_left] at param
  refine param.trans ?_
  rw [dealerSeedKeys, runIn_dealerDraws]
  simp only [sampleSeeds, samplePairKeys, bind_map_left, map_bind, map_pure]
  rfl

end Dealer

/-! ## The bound -/

section Bound

/-- The derivation cells of the terms and of the pairs repeat with probability at most
`derivedKeyCollision`. -/
private theorem keyCells_collision_le :
    (Pr{let own ← allParts (C := C)}[¬ (keyEntries.map (HiddenEntry.cell own)).Nodup]).toReal ≤
      derivedKeyCollision C := by
  set ε : ℝ≥0∞ := (2 ^ 256 : ℝ≥0∞)⁻¹
  have hε : ε ≠ ⊤ := ENNReal.inv_ne_top.2 (pow_ne_zero _ two_ne_zero)
  have hε1 : ε ≤ 1 := ENNReal.inv_le_one.2 (one_le_pow₀ one_le_two)
  have split : ∀ own : C.Party → Parts C, keyEntries.map (HiddenEntry.cell own) =
      C.terms.map (fun T => deriveBytes .seedGen .term
        ((C.parties.filter (· ∈ C.holders T)).map fun j => (own j).term T)) ++
      (Finset.univ : Finset C.Pair).toList.map (fun p =>
        deriveBytes .seedGen .pair [(own p.1.1).pair p.1.2, (own p.1.2).pair p.1.1]) := fun own => by
    simp only [keyEntries, List.map_append, List.map_map]
    rfl
  have lenT : C.terms.length = termCount C := by
    rw [Committee.terms, Finset.length_toList, Finset.card_univ, Fintype.card_finset_len,
      Fintype.card_fin]
    rfl
  have lenP : (Finset.univ : Finset C.Pair).toList.length ≤ C.n.choose 2 := by
    rw [Finset.length_toList, Finset.card_univ]
    exact card_pair_le
  have hprob : Pr{let own ← allParts (C := C)}[¬ (keyEntries.map (HiddenEntry.cell own)).Nodup] ≤
      ((termCount C).choose 2 : ℝ≥0∞) * (ε * ε) + ((C.n.choose 2).choose 2 : ℝ≥0∞) * ε := by
    refine (prEvent_mono _ _ (fun own =>
      ¬ (C.terms.map (fun T => deriveBytes .seedGen .term
        ((C.parties.filter (· ∈ C.holders T)).map fun j => (own j).term T))).Nodup ∨
      ¬ ((Finset.univ : Finset C.Pair).toList.map (fun p =>
        deriveBytes .seedGen .pair [(own p.1.1).pair p.1.2, (own p.1.2).pair p.1.1])).Nodup)
      fun own h => by
        rw [split own] at h
        by_contra hn
        simp only [not_or, not_not] at hn
        refine h (List.Nodup.append hn.1 hn.2 fun x hx hy => ?_)
        obtain ⟨T, -, rfl⟩ := List.mem_map.1 hx
        obtain ⟨p, -, e⟩ := List.mem_map.1 hy
        exact absurd (deriveBytes_inj e).1 (by decide)).trans ?_
    refine (prEvent_or_le _ _ _).trans (add_le_add ?_ ?_)
    · refine (prEvent_not_nodup_terms_le C.terms (Finset.nodup_toList _)).trans ?_
      rw [lenT]
    · refine (prEvent_not_nodup_pairs_le _ (Finset.nodup_toList _)).trans ?_
      gcongr
  have hT : ((termCount C).choose 2 : ℝ≥0∞) ≤ (termCount C ^ 2 : ℕ) := by
    exact_mod_cast (Nat.choose_le_pow (termCount C) 2).trans (by simp)
  have hP : ((C.n.choose 2).choose 2 : ℝ≥0∞) ≤ (C.n.choose 2 ^ 2 : ℕ) := by
    exact_mod_cast (Nat.choose_le_pow (C.n.choose 2) 2).trans (by simp)
  have hεε : ε * ε ≤ ε := by
    calc ε * ε ≤ ε * 1 := by gcongr
      _ = ε := mul_one ε
  have hsum : ((termCount C).choose 2 : ℝ≥0∞) * (ε * ε) + ((C.n.choose 2).choose 2 : ℝ≥0∞) * ε ≤
      ((termCount C ^ 2 + C.n.choose 2 ^ 2 : ℕ) : ℝ≥0∞) * ε :=
    calc ((termCount C).choose 2 : ℝ≥0∞) * (ε * ε) + ((C.n.choose 2).choose 2 : ℝ≥0∞) * ε
        ≤ ((termCount C ^ 2 : ℕ) : ℝ≥0∞) * ε + ((C.n.choose 2 ^ 2 : ℕ) : ℝ≥0∞) * ε :=
          add_le_add (mul_le_mul' hT hεε) (mul_le_mul' hP le_rfl)
      _ = ((termCount C ^ 2 + C.n.choose 2 ^ 2 : ℕ) : ℝ≥0∞) * ε := by
          rw [Nat.cast_add, add_mul]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hε)
    (hprob.trans hsum)).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, derivedKeyCollision, div_eq_mul_inv]

end Bound

/-! ## The keys of the seed generation are near the keys of the dealer -/

section Near

variable [Field E] [Algebra Bit E] (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E)
  (F : MpcFamily C) (mode : ReshareMode)

variable {F} in
omit [Field E] [Algebra Bit E] in
/-- **The keys of the honest seed generation are near the keys of the dealer**, within
`derivedKeyCollision`. -/
private theorem seedKeysNearDealer : SeedKeysNearDealer (C := C) E aes Th := by
  unfold SeedKeysNearDealer
  let : MeasurableSpace (C.Party → Option (Tsig.Keys C)) := ⊤
  have honest := honestSeedKeys_evalDistEq (C := C) (E := E) aes Th
  have dealer : dealerSeedKeys (C := C) Th =ᵈ
      (allParts (C := C) >>= fun _ => dealerSeedKeys (C := C) Th) := (EvalDistEq.bind_const _ _).symm
  calc measureTVDist (honestSeedKeys E aes Th) (dealerSeedKeys (C := C) Th)
      = measureTVDist (allParts (C := C) >>= fun own =>
          presampleCells (keyCells own).dedup (baseCache Th) >>= fun s =>
            (pure (keysAt own fun b => (s b).getD 0) : ProbComp _))
          (allParts (C := C) >>= fun _ => dealerSeedKeys (C := C) Th) := by
        unfold measureTVDist
        rw [honest.evalDist_eq, dealer.evalDist_eq]
    _ ≤ (Pr{let own ← allParts (C := C)}[¬ (keyEntries.map (HiddenEntry.cell own)).Nodup]).toReal :=
        measureTVDist_bind_left_le_prEvent_of_evalDistEq _ _ _ _ fun own h =>
          (keysAt_evalDistEq own (not_not.1 h) _).trans (freshKeys_evalDistEq Th)
    _ ≤ derivedKeyCollision C := keyCells_collision_le

/-- For a separated family, `mpcCompletenessError` bounds both missing outputs or keys and the
statistical distance from the dealer. The key comparison contributes the probability that
derivation cells coincide. -/
theorem mpcCompletenessHidden [Fintype E] (sep : F.Separated) : MpcCompletenessHidden aes Th K F mode :=
  mpcCompletenessHidden_of_keys (sep := sep) aes Th K F mode (seedKeysNearDealer aes Th)

end Near

end ThresholdLeanXmss.Mpc
