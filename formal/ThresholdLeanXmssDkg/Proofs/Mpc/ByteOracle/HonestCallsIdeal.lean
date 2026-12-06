module

public import ThresholdLeanXmssDkg.Proofs.Mpc.ByteOracle.HonestCallsTree

/-!
# The programs of the dealer by name make no keyed byte call outside the held keys

In the ideal game the keys of the count are `heldKeySet` of the seed generation and the fresh seeds
and pair keys of the dealer (`dealerKeySet`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.Hash.Keccak (lanesBytes)
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS
attribute [local instance] Classical.propDecidable

variable {C : Committee} {E P : Type}

/-! ## The keys of the count -/

/-- Each operator pair gives a distinct unordered pair of committee members, so the number of
such subsets bounds the pair count. -/
private theorem card_pair_le_choose : Fintype.card C.Pair ≤ C.n.choose 2 := by
  have hc := Sym2.card_subtype_not_diag (α := C.Party)
  rw [Fintype.card_fin] at hc
  rw [← hc]
  let f (p : C.Pair) : {a : Sym2 C.Party // ¬ a.IsDiag} :=
    ⟨Sym2.mk p.1.1 p.1.2, fun hd => p.2.ne (Sym2.mk_isDiag_iff.mp hd)⟩
  apply Fintype.card_le_of_injective f
  rintro ⟨p, hp⟩ ⟨q, hq⟩ h
  rcases Sym2.mk_eq_mk_iff.mp (congrArg Subtype.val h) with he | he
  · exact Subtype.ext he
  · change p = q.swap at he
    subst p
    exact (lt_asymm hp hq).elim

/-- **Dealer key set**. It contains the held keys, the zero seed and the dealer's fresh term
seeds and pair keys. -/
def dealerKeySet (keys : C.Party → Option (Tsig.Keys C)) (fresh : C.Term → Seed)
    (pairs : C.Pair → Seed) : Finset Seed :=
  heldKeySet keys ∪ (Finset.univ.image fresh ∪ Finset.univ.image pairs)

/-- The dealer key set contains at most the held-key budget plus the dealer's term and pair key
budget. -/
theorem card_dealerKeySet_le (keys : C.Party → Option (Tsig.Keys C)) (fresh : C.Term → Seed)
    (pairs : C.Pair → Seed) :
    (dealerKeySet keys fresh pairs).card ≤ heldKeyCount C + prssKeyCount C := by
  have h1 := card_heldKeySet_le_heldKeyCount keys
  have h2 : (Finset.univ.image fresh).card ≤ termCount C :=
    Finset.card_image_le.trans (by rw [Finset.card_univ, card_term_eq])
  have h3 : (Finset.univ.image pairs).card ≤ C.n.choose 2 :=
    Finset.card_image_le.trans (by rw [Finset.card_univ]; exact card_pair_le_choose)
  have h4 := Finset.card_union_le (heldKeySet keys) (Finset.univ.image fresh ∪ Finset.univ.image pairs)
  have h5 := Finset.card_union_le (Finset.univ.image fresh) (Finset.univ.image pairs)
  unfold dealerKeySet prssKeyCount
  omega

/-! ## The programs of the dealer by name -/

section Dealer

variable (aes : Aes) (D : Coalition C) (p : KeyName C → Seed) (Fs : Finset Seed) [Field E]
  [Algebra Bit E] (K : Constants C E) (F : MpcFamily C) (unkeyed : F.KeyedCellsFree) (mode : ReshareMode)

variable {F} in
private theorem namedHash_toHash_lanes_allQueries (x : Array UInt64)
    (hx : ¬ KeyedCellInput (C := C) (keyCell (C := C)) (lanesBytes x)) :
    AllQueriesSatisfy ((namedHash aes D p Finset.univ).toHash.lanes x)
      fun t => ¬ KeyedByte (C := C) (keyCell (C := C)) Fs t :=
  (isQueryBoundP_zero_iff _ _).1 ((namedHash_lanes_keyedFree aes D p Fs x hx).of_imp
    fun _ ht => not_not.mp ht)

variable {F} in
private theorem namedHash_toHash_prf_allQueries (seed : Seed) (hseed : seed ∈ Fs ∨ ∃ n, p n = seed)
    (x : Tsig.Point) :
    AllQueriesSatisfy ((namedHash aes D p Finset.univ).toHash.prf seed x)
      fun t => ¬ KeyedByte (C := C) (keyCell (C := C)) Fs t :=
  (isQueryBoundP_zero_iff _ _).1 ((namedHash_prf_keyedFree aes D p Fs seed hseed x).of_imp
    fun _ ht => not_not.mp ht)

include unkeyed in
/-- The programs of a ceremony with the dealer, before the phase, make no keyed byte call outside
`Fs` by name, when the seeds of the dealer and of the emulation are keys of `Fs` or placeholders. -/
private theorem dealerSessionParties_keyedFree (dealer seeds : C.Term → Seed)
    (hdealer : ∀ T, dealer T ∈ Fs ∨ ∃ n, p n = dealer T)
    (hseeds : ∀ T, seeds T ∈ Fs ∨ ∃ n, p n = seeds T) (keys : C.Party → Option (Tsig.Keys C))
    (session : ℕ) (tree : F.Request) :
    IsQueryBoundP (dealerSessionParties F (namedHash aes D p Finset.univ) K mode D dealer
      seeds keys session tree) (KeyedByte (C := C) (keyCell (C := C)) Fs) 0 := by
  have hclear := clearFrom_allQueries_of (P := F.Pub) (namedHash aes D p Finset.univ).toHash _
    (namedHash_toHash_lanes_allQueries aes D p Fs) seeds
    (fun T x => namedHash_toHash_prf_allQueries aes D p Fs _ (hseeds T) x)
    (F.program (gameParam D keys) tree)
    (unkeyed.program_unkeyed _ _)
  unfold dealerSessionParties simulatedSessionParties
  refine isQueryBoundP_bind_zero _ _ (evaluate_namedHash_keyedFree aes D p Fs unkeyed dealer hdealer _ tree)
    fun _ => isQueryBoundP_bind_zero _ _ ?_ fun _ => isQueryBoundP_pure _ _ _
  exact ((isQueryBoundP_zero_iff _ _).2 (hclear _)).of_imp fun _ ht => not_not.mpr ht

/-- The programs of a ceremony with the dealer are emulated programs. -/
private theorem mem_support_dealerSessionParties {ι : Type} {hs : OracleSpec ι}
    (hash : Hash C (OracleComp (unifSpec + hs))) (dealer seeds : C.Term → Seed)
    (keys : C.Party → Option (Tsig.Keys C)) (session : ℕ) (tree : F.Request)
    (parties : C.Party → PartyM hs C E RealSpec F.Out)
    (h : parties ∈ support (dealerSessionParties F hash K mode D dealer seeds keys session
      tree)) :
    ∃ shifts, parties = fun i =>
      emulatedSessionParty F hash K mode D shifts session i (keys i) tree := by
  unfold dealerSessionParties simulatedSessionParties at h
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at h
  obtain ⟨_, _, _, _, rfl⟩ := h
  exact ⟨_, rfl⟩

include unkeyed in
/-- The real emulated program of an operator whose keys have `G` makes byte calls at keyed cells
only under keys of `G`. -/
private theorem emulatedParty_keyedIn (G : Seed → Prop) (shifts : List (List Bit)) (session : ℕ)
    (i : C.Party) (keys : Option (Tsig.Keys C)) (tree : F.Request)
    (h : ∀ k, keys = some k → (∀ T, G (k.seed T)) ∧ ∀ j, G (k.pairKey j)) :
    POk (KeyedIn G) (emulatedSessionParty F (hiddenHash (romHash C aes) D) K mode D shifts
      session i keys tree) := by
  cases keys with
  | none => exact pOk_failure
  | some k =>
    unfold emulatedSessionParty Program.party
    refine POk.bind (exec_keyedIn G aes D K _ _ _ (unkeyed.program_unkeyed _ _) _
      (ctxIn_contextOf G _ _ (h k rfl).1 (h k rfl).2)) fun s => ?_
    split
    · exact pOk_pure _
    · exact pOk_failure

include unkeyed in
/-- Under the table `v`, the emulated program by name makes byte calls at keyed cells only under
keys of `G`, when the keys after the map `p n ↦ v n` have `G`. -/
private theorem namedEmulatedParty_keyedIn (v : KeyName C → Seed) (G : Seed → Prop)
    (shifts : List (List Bit)) (session : ℕ) (i : C.Party) (keys : Option (Tsig.Keys C)) (tree : F.Request)
    (h : ∀ k, keys = some k → (∀ T, G (placeMap p v Finset.univ (k.seed T))) ∧
      ∀ j, G (placeMap p v Finset.univ (k.pairKey j))) :
    Reach (PartyQuery C E fun t => KeyedIn G (namedQuery keyCell v t)) (fun _ => True)
      (emulatedSessionParty F (namedHash aes D p Finset.univ) K mode D shifts session i
        keys tree).run := by
  have h1 := emulatedParty_keyedIn aes D K F unkeyed mode G shifts session i
    (keys.map (relabelKeys (placeMap p v Finset.univ))) tree fun k hk => by
      obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.1 hk
      exact h k' hk'
  rw [emulatedSessionParty_relabel, ← mapDkgHash_namedHash, ← mapParty_emulatedSessionParty] at h1
  exact reach_of_simulateQ_partyImpl_namedImpl keyCell v _ h1

include unkeyed in
/-- The emulated programs by name make no keyed byte call outside `Fs`, when each of their keys is a
key of `Fs` or a placeholder. -/
private theorem emulatedParty_honestCalls (hinj : Function.Injective p) (shifts : List (List Bit))
    (session : ℕ) (i : C.Party) (keys : Option (Tsig.Keys C)) (tree : F.Request)
    (hkeys : ∀ k, keys = some k →
      (∀ T, k.seed T ∈ Fs ∨ ∃ n, p n = k.seed T) ∧ ∀ j, k.pairKey j ∈ Fs ∨ ∃ n, p n = k.pairKey j) :
    IsQueryBoundP (emulatedSessionParty F (namedHash aes D p Finset.univ) K mode D shifts
      session i keys tree).run
      (AnySpec.PartyCounted (C := C) (E := E) (KeyedByte (C := C) (keyCell (C := C)) Fs)) 0 :=
  isQueryBoundP_keyedByte_of_tables _ fun v =>
    namedEmulatedParty_keyedIn aes D p K F unkeyed mode v _ shifts session i keys tree fun k hk =>
      ⟨fun T => placeMap_mem hinj v Fs ((hkeys k hk).1 T),
        fun j => placeMap_mem hinj v Fs ((hkeys k hk).2 j)⟩

/-- **Dealer call restriction**. The dealer programs, honest emulated operators and dealer tree
make no byte call at a keyed cell outside `Fs`. -/
def DealerHonestCalls (dealer seeds : C.Term → Seed) (keys : C.Party → Option (Tsig.Keys C))
    (publicParam : PublicParam) : Prop :=
  (∀ session tree, IsQueryBoundP (dealerSessionParties F (namedHash aes D p Finset.univ) K mode D dealer seeds keys session tree) (KeyedByte (C := C) (keyCell (C := C)) Fs) 0) ∧
  (∀ session tree, ∀ parties ∈ support (dealerSessionParties F (namedHash aes D p Finset.univ) K mode D dealer seeds keys session tree), ∀ j, j ∉ D.1 →
      IsQueryBoundP (parties j).run
        (AnySpec.PartyCounted (C := C) (E := E) (KeyedByte (C := C) (keyCell (C := C)) Fs)) 0) ∧
  ∀ tree, IsQueryBoundP (F.evaluate (namedHash aes D p Finset.univ).toHash publicParam dealer tree)
    (KeyedByte (C := C) (keyCell (C := C)) Fs) 0

include unkeyed in
/-- **The honest calls of the ideal game by name** on the dealt keys of placeholders, with the tree
of the dealer on the seeds of the real dealt keys, make no keyed byte call outside `dealerKeySet`. -/
theorem dealerHonestCalls {S : Type}
    (y : (S × (C.Party → Option (Tsig.Keys C)) × Bool) × (C.Term → Seed) × (C.Pair → Seed))
    (hp : Placeholders y.1.2.1 p) :
    DealerHonestCalls aes D p (dealerKeySet y.1.2.1 y.2.1 y.2.2) K F mode
      (gameSeeds D (committed y.1.2.2 (dealtOf D y)))
      (gameSeeds D (committed y.1.2.2 (dealtOf D (y.1, fun T => p (.term T), fun q => p (.pair q)))))
      (committed y.1.2.2 (dealtOf D (y.1, fun T => p (.term T), fun q => p (.pair q))))
      (gameParam D (committed y.1.2.2 (dealtOf D y))) := by
  set Fs := dealerKeySet y.1.2.1 y.2.1 y.2.2
  have hzero : zeroSeed ∈ Fs := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  have hheld : ∀ s, s ∈ heldKeySet y.1.2.1 ∨ (∃ n, p n = s) → s ∈ Fs ∨ ∃ n, p n = s :=
    fun s => Or.imp_left (Finset.mem_union_left _)
  have hplace : ∀ i k, committed y.1.2.2 (dealtOf D (y.1, fun T => p (.term T),
      fun q => p (.pair q))) i = some k →
      (∀ T, k.seed T ∈ Fs ∨ ∃ n, p n = k.seed T) ∧ ∀ j, k.pairKey j ∈ Fs ∨ ∃ n, p n = k.pairKey j :=
    fun i k hk => ⟨fun T => hheld _ ((dealtOf_placeholder_keys_mem D y.1 p _ i k hk).1 T),
      fun j => hheld _ ((dealtOf_placeholder_keys_mem D y.1 p _ i k hk).2 j)⟩
  have hreal : ∀ i k, committed y.1.2.2 (dealtOf D y) i = some k →
      ∀ T, k.seed T ∈ Fs ∨ ∃ n, p n = k.seed T := fun i k hk T => by
    rcases (dealtOf_keys_mem D y (fun s => s ∈ Finset.univ.image y.2.1 ∪ Finset.univ.image y.2.2)
      (fun T => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ T)))
      (fun q => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ q)))
      _ i k hk).1 T with h | h
    · exact Or.inl (Finset.mem_union_left _ h)
    · exact Or.inl (Finset.mem_union_right _ h)
  have hdealer := gameSeeds_mem D p Fs _ hzero hreal
  have hseeds := gameSeeds_mem D p Fs _ hzero fun i k hk => (hplace i k hk).1
  refine ⟨fun session tree => dealerSessionParties_keyedFree aes D p Fs K F unkeyed mode _ _ hdealer
    hseeds _ session tree, fun session tree parties hparties j _ => ?_, fun tree =>
      evaluate_namedHash_keyedFree aes D p Fs unkeyed _ hdealer _ tree⟩
  obtain ⟨shifts, rfl⟩ := mem_support_dealerSessionParties D K F mode _ _ _ _ session tree
    parties hparties
  exact emulatedParty_honestCalls aes D p Fs K F unkeyed mode hp.1 shifts session j _ tree
    fun k hk => hplace j k hk

end Dealer

end ThresholdLeanXmss.Mpc
