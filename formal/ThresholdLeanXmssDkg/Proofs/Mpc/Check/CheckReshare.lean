module

public import ThresholdLeanXmssDkg.Proofs.Mpc.HonestExecution.CompleteCoin

/-!
# The reshare of elements of the check in an honest run

When the pair streams of two operators agree and the holders of a term draw one stream value, the
holders of each term get one new share, and the new shares sum to the reshared values.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

section Reshare

variable [Field E] [Algebra Bit E] (hash : Hash C (OracleComp (unifSpec + hs))) (K : Constants C E)
  (ctx : C.Party → Context C) (v : C.Party → ℕ → E) (count : ℕ) (rz : C.Party → PrssOutput C E)
  (inbox : C.Party → Mail C E)

/-- The share of a filled term `T = filled k₀` at each holder is the value `u` of `k₀`. -/
private theorem reshareZ_filled (self : ∀ i, (ctx i).self = i)
    (inH : ∀ i j, j ≠ i → inbox i j = reshareOut hash K (ctx j) (v j) count (rz j) i)
    (k₀ : C.Party) (i : C.Party) (hi : i ∈ C.holders (K.filled k₀)) (g : ℕ) (hg : g < count) :
    reshareZ hash K (ctx i) (v i) count (rz i) (inbox i) (K.filled k₀) g =
      reshareU K (ctx k₀) (v k₀) (rz k₀) g := by
  have single : Finset.univ.filter (fun k : C.Party => K.filled k = K.filled k₀) = {k₀} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hk => K.filled.injective hk, fun hk => hk ▸ rfl⟩
  have hf : K.filled k₀ ∈ filledTerms K := Finset.mem_map_of_mem _ (Finset.mem_univ k₀)
  have hi' : ¬ ((ctx i).self ∉ C.holders (K.filled k₀) ∨ count ≤ g) := by
    rw [self i]; simp [hi, hg]
  unfold reshareZ
  rw [ite_eq_right hi', ite_eq_left hf, single, Finset.sum_singleton, self i]
  by_cases e : k₀ = i
  · subst e
    exact ite_eq_left rfl
  · rw [ite_eq_right e, inH i k₀ e]
    unfold reshareOut
    have send : i ≠ (ctx k₀).self ∧ i ∈ C.holders (K.filled (ctx k₀).self) := by
      rw [self k₀]
      exact ⟨Ne.symm e, hi⟩
    rw [ite_eq_left send]
    exact vector_getD hg _

/-- The holders of each term get one new share. -/
theorem reshareZ_same (self : ∀ i, (ctx i).self = i)
    (inH : ∀ i j, j ≠ i → inbox i j = reshareOut hash K (ctx j) (v j) count (rz j) i)
    (terms : ∀ T i j, i ∈ C.holders T → j ∈ C.holders T → ∀ g < count,
      (rz i).1 T g = (rz j).1 T g)
    (T : C.Term) (i j : C.Party) (hi : i ∈ C.holders T) (hj : j ∈ C.holders T) (g : ℕ) :
    reshareZ hash K (ctx i) (v i) count (rz i) (inbox i) T g =
      reshareZ hash K (ctx j) (v j) count (rz j) (inbox j) T g := by
  by_cases hg : count ≤ g
  · unfold reshareZ
    simp [hg]
  have hg' : g < count := by omega
  by_cases hf : T ∈ filledTerms K
  · obtain ⟨k₀, _, rfl⟩ := Finset.mem_map.1 hf
    rw [reshareZ_filled hash K ctx v count rz inbox self inH k₀ i hi g hg',
      reshareZ_filled hash K ctx v count rz inbox self inH k₀ j hj g hg']
  · unfold reshareZ
    have hi' : ¬ ((ctx i).self ∉ C.holders T ∨ count ≤ g) := by rw [self i]; simp [hi, hg]
    have hj' : ¬ ((ctx j).self ∉ C.holders T ∨ count ≤ g) := by rw [self j]; simp [hj, hg]
    rw [ite_eq_right hi', ite_eq_right hj', ite_eq_right hf, ite_eq_right hf]
    exact terms T i j hi hj g hg'

/-- The shares of the owners sum to the reshared values because the pair pads and term pads
cancel. -/
theorem reshareZ_total [CharP E 2] (self : ∀ i, (ctx i).self = i)
    (inH : ∀ i j, j ≠ i → inbox i j = reshareOut hash K (ctx j) (v j) count (rz j) i)
    (_terms : ∀ T i j, i ∈ C.holders T → j ∈ C.holders T → ∀ g < count,
      (rz i).1 T g = (rz j).1 T g)
    (pairs : ∀ i j, i ≠ j → ∀ g < count, (rz i).2 j g = (rz j).2 i g) (g : ℕ) (hg : g < count) :
    ∑ T, reshareZ hash K (ctx (K.owner T)) (v (K.owner T)) count (rz (K.owner T))
      (inbox (K.owner T)) T g = ∑ i, v i g := by
  have two : ∀ x : E, x + x = 0 := fun x => CharTwo.add_self_eq_zero x
  let pad : C.Term → E := fun T => (rz (K.owner T)).1 T g
  have unfilled : ∀ T, T ∉ filledTerms K →
      reshareZ hash K (ctx (K.owner T)) (v (K.owner T)) count (rz (K.owner T))
        (inbox (K.owner T)) T g = pad T := by
    intro T hf
    unfold reshareZ
    have hi' : ¬ ((ctx (K.owner T)).self ∉ C.holders T ∨ count ≤ g) := by
      rw [self]; simp [K.owner_held T, hg]
    rw [ite_eq_right hi', ite_eq_right hf]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ filledTerms K)]
  have filledPart : ∑ T ∈ Finset.univ.filter (· ∈ filledTerms K),
      reshareZ hash K (ctx (K.owner T)) (v (K.owner T)) count (rz (K.owner T))
        (inbox (K.owner T)) T g = ∑ k, reshareU K (ctx k) (v k) (rz k) g := by
    rw [show Finset.univ.filter (· ∈ filledTerms K) = filledTerms K by ext; simp]
    unfold filledTerms
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact reshareZ_filled hash K ctx v count rz inbox self inH k _ (K.owner_held _) g hg
  rw [filledPart, Finset.sum_congr rfl fun T hT => unfilled T (Finset.mem_filter.1 hT).2]
  unfold reshareU
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have pairZero : ∑ k, ∑ j ∈ Finset.univ.erase (ctx k).self, (rz k).2 j g = 0 := by
    simp only [self]
    exact sum_offDiag_symm (fun k j => (rz k).2 j g) fun k j h => pairs k j h g hg
  have owned : ∑ k, ∑ T ∈ Finset.univ.filter
      (fun T => T ∉ filledTerms K ∧ K.owner T = (ctx k).self), (rz k).1 T g =
      ∑ T ∈ Finset.univ.filter (· ∉ filledTerms K), pad T := by
    simp only [self, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hf : T ∈ filledTerms K
    · simp [hf]
    · simp only [hf, not_false_eq_true, true_and, ite_true]
      rw [Finset.sum_ite_eq]
      simp [pad]
  rw [pairZero, owned, add_zero, add_assoc, two, add_zero]

end Reshare

section Round

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]
  (real : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E] (K : Constants C E)

/-- The pair values of PRSS draws that read only cached values are the cached draws of the pairs. -/
theorem checkDraws_pair (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C)))
    (ctx : Context C) (idx count ρ : ℕ) (W : World hs C) (rz : PrssOutput C E)
    (h : Settled W (checkDraws hash K ctx idx count ρ) rz) (j : C.Party) (hj : j ≠ ctx.self) :
    rz.2 j = settledValue W ((elementCodec hash K).draw (.pair (C.pairOf ctx.self j (Ne.symm hj)))
      (ctx.prss.pair j) ρ idx count) fun _ => 0 := by
  unfold checkDraws at h
  obtain ⟨r, -, rest⟩ := Settled.bind_inv h
  obtain ⟨Z, hZ, hz⟩ := Settled.bind_inv rest
  obtain rfl := Settled.unique hz (Settled.of_pure W _)
  obtain ⟨-, rfl⟩ := Settled.mapM_inv (fun _ => 0) C.parties hZ
  simp [List.getD_eq_getElem?_getD, Committee.parties, hj]

/-- In a round of a reshare of elements of the check with no corrupt operator, all operators live,
one label and the dealt keys, every operator ends with its new shares, the holders of each term
get one new share, and the new shares of the owners sum to the reshared values. -/
theorem reshareRound_common [CharP E 2] {ρ₀ α : Type} (count fuel : ℕ) (ctxOf : ρ₀ → Context C)
    (labelOf : ρ₀ → ℕ) (vOf : ρ₀ → ℕ → E) (k : ρ₀ → PrssOutput C E → Mail C E → α)
    (prog : ρ₀ → PartyM (StreamWorld hs C) C E RealSpec α)
    (hx : ∀ e, prog e = oneRound (checkDraws (hiddenHash real noCoalition) K (ctxOf e) 0 count
        (labelOf e)) (reshareOut (hiddenHash real noCoalition) K (ctxOf e) (vOf e) count)
      (fun rz inbox => pure (some (k e rz inbox))))
    (c : ((liftNet (honestNet : NetAdversary hs C E)).State × (C.Party → Option ρ₀)) × World hs C)
    (z : ((liftNet (honestNet : NetAdversary hs C E)).State × (C.Party → Option α)) × World hs C)
    (hz : z ∈ support (cutPhase noCoalition (liftNet honestNet) (fuel + 1) prog c))
    (live : ∀ i, ∃ e, c.1.2 i = some e) (self : ∀ i e, c.1.2 i = some e → (ctxOf e).self = i)
    (ρ : ℕ) (label : ∀ i e, c.1.2 i = some e → labelOf e = ρ) (seeds : C.Term → Seed)
    (pairSeed : C.Pair → Seed)
    (keys : ∀ i e T, c.1.2 i = some e → i ∈ C.holders T → (ctxOf e).prss.term T = seeds T)
    (pairKeys : ∀ i e j (h : j ≠ i), c.1.2 i = some e →
      (ctxOf e).prss.pair j = pairSeed (C.pairOf i j (Ne.symm h))) :
    c.2 ≤ z.2 ∧ ∃ (rz : C.Party → PrssOutput C E) (inbox : C.Party → Mail C E),
      (∀ j e, c.1.2 j = some e → z.1.2 j = some (k e (rz j) (inbox j))) ∧
      (∀ T i j ei ej, c.1.2 i = some ei → c.1.2 j = some ej → i ∈ C.holders T →
        j ∈ C.holders T → ∀ g,
          reshareZ (hiddenHash real noCoalition) K (ctxOf ei) (vOf ei) count (rz i) (inbox i) T g =
            reshareZ (hiddenHash real noCoalition) K (ctxOf ej) (vOf ej) count (rz j) (inbox j) T g) ∧
      ∀ ent : C.Party → ρ₀, (∀ i, c.1.2 i = some (ent i)) → ∀ g < count,
        ∑ T, reshareZ (hiddenHash real noCoalition) K (ctxOf (ent (K.owner T)))
          (vOf (ent (K.owner T))) count (rz (K.owner T)) (inbox (K.owner T)) T g =
          ∑ i, vOf (ent i) g := by
  have honest : ∀ i : C.Party, i ∉ (noCoalition (C := C)).1 := fun i => by simp [noCoalition]
  obtain ⟨le, rs, sent, -, locs, each⟩ := cutPhase_oneRound_facts (ρ := PrssOutput C E) noCoalition
    (fun e => checkDraws (hiddenHash real noCoalition) K (ctxOf e) 0 count (labelOf e))
    (fun e => reshareOut (hiddenHash real noCoalition) K (ctxOf e) (vOf e) count)
    (fun e rz inbox => pure (some (k e rz inbox))) honest (liftNet honestNet) fuel prog
    (by exact hx) c z (by exact hz)
  let ent : C.Party → ρ₀ := fun i => Classical.choose (live i)
  have hent : ∀ i, c.1.2 i = some (ent i) := fun i => Classical.choose_spec (live i)
  have uniq : ∀ i e, c.1.2 i = some e → e = ent i := fun i e he =>
    Option.some.inj (he.symm.trans (hent i))
  let rz : C.Party → PrssOutput C E := fun i => (rs i).getD (fun _ _ => 0, fun _ _ => 0)
  have hrs : ∀ i, rs i = some (rz i) := by
    intro i
    obtain ⟨r, hr, -⟩ := locs i _ (hent i)
    simp [rz, hr]
  let inbox : C.Party → Mail C E := entryInbox noCoalition
    (fun e => checkDraws (hiddenHash real noCoalition) K (ctxOf e) 0 count (labelOf e))
    (fun e => reshareOut (hiddenHash real noCoalition) K (ctxOf e) (vOf e) count)
    (fun e rz inbox => (pure (some (k e rz inbox)) : OracleComp (unifSpec + StreamWorld hs C) _))
    c.1.2 rs sent
  have settled : ∀ i, Settled z.2 (checkDraws (hiddenHash real noCoalition) K (ctxOf (ent i)) 0
      count (labelOf (ent i))) (rz i) := by
    intro i
    obtain ⟨r, hr, reached⟩ := locs i _ (hent i)
    obtain rfl : r = rz i := Option.some.inj (hr.symm.trans (hrs i))
    exact reached.settled (cachedOnly_checkDraws real K _ _ _ _)
  have selfE : ∀ i, (ctxOf (ent i)).self = i := fun i => self i _ (hent i)
  have inH : ∀ i j, j ≠ i → inbox i j = reshareOut (hiddenHash real noCoalition) K
      (ctxOf (ent j)) (vOf (ent j)) count (rz j) i := fun i j _ =>
    entryInbox_live noCoalition _ _ _ (honest j) (hent j) (hrs j)
  have terms : ∀ T i j, i ∈ C.holders T → j ∈ C.holders T → ∀ g < count,
      (rz i).1 T g = (rz j).1 T g := by
    intro T i j hi hj g _
    have hi' : (ctxOf (ent i)).self ∈ C.holders T := (selfE i).symm ▸ hi
    have hj' : (ctxOf (ent j)).self ∈ C.holders T := (selfE j).symm ▸ hj
    rw [checkDraws_term K _ _ _ _ _ _ _ (settled i) T hi', checkDraws_term K _ _ _ _ _ _ _
      (settled j) T hj', keys i _ T (hent i) hi, keys j _ T (hent j) hj, label i _ (hent i),
      label j _ (hent j)]
  have pairs : ∀ i j, i ≠ j → ∀ g < count, (rz i).2 j g = (rz j).2 i g := by
    intro i j hij g _
    have hj' : j ≠ (ctxOf (ent i)).self := (selfE i).symm ▸ Ne.symm hij
    have hi' : i ≠ (ctxOf (ent j)).self := (selfE j).symm ▸ hij
    rw [checkDraws_pair K _ _ _ _ _ _ _ (settled i) j hj', checkDraws_pair K _ _ _ _ _ _ _
      (settled j) i hi', pairKeys i _ j (Ne.symm hij) (hent i), pairKeys j _ i hij (hent j),
      label i _ (hent i), label j _ (hent j)]
    have e1 : C.pairOf (ctxOf (ent i)).self j (Ne.symm hj') = C.pairOf i j hij := by
      simp only [selfE]
    have e2 : C.pairOf (ctxOf (ent j)).self i (Ne.symm hi') = C.pairOf i j hij := by
      simp only [selfE]
      exact pairOf_comm' j i (Ne.symm hij)
    rw [e1, e2, pairOf_comm' j i (Ne.symm hij)]
  refine ⟨le, rz, inbox, fun j e he => ?_, fun T i j ei ej hi hj hiT hjT g => ?_,
    fun ent' hent' g hg => ?_⟩
  · obtain rfl := uniq j e he
    have noAbort : (C.parties.any fun l => Msg.isAbort (inbox j l)) = false := by
      simp only [List.any_eq_false]
      intro l _
      dsimp only [inbox]
      rw [entryInbox_live noCoalition _ _ _ (honest l) (hent l) (hrs l)]
      unfold reshareOut
      split_ifs <;> simp [Msg.isAbort, elementCodec]
    exact ((each j).2 _ _ (hent j) (hrs j) noAbort).eq_of_settled (Settled.of_pure _ _)
  · obtain rfl := uniq i ei hi
    obtain rfl := uniq j ej hj
    exact reshareZ_same (hiddenHash real noCoalition) K (fun i => ctxOf (ent i))
      (fun i => vOf (ent i)) count rz inbox selfE inH terms T i j hiT hjT g
  · obtain rfl : ent' = ent := funext fun i => uniq i _ (hent' i)
    exact reshareZ_total (hiddenHash real noCoalition) K (fun i => ctxOf (ent i))
      (fun i => vOf (ent i)) count rz inbox selfE inH terms pairs g hg

/-- With dealt keys, a common label and all operators honest and live, the extra frame test passes
under the stated condition on the extra parts. Holders receive equal shares per term, and the
owners' shares sum to the reshared values. -/
theorem reshareExtraRound_common [CharP E 2] {ρ₀ α : Type} (count fuel : ℕ)
    (ctxOf : ρ₀ → Context C) (labelOf : ρ₀ → ℕ) (vOf : ρ₀ → ℕ → E) (extraOf : ρ₀ → Mail C E)
    (okOf : ρ₀ → Mail C E → Prop) (k : ρ₀ → PrssOutput C E → Mail C E → α)
    (prog : ρ₀ → PartyM (StreamWorld hs C) C E RealSpec α)
    (hx : ∀ e, prog e = oneRound (checkDraws (hiddenHash real noCoalition) K (ctxOf e) 0 count
        (labelOf e)) (reshareExtraOut (hiddenHash real noCoalition) K (ctxOf e) (vOf e) count
          (extraOf e))
      (fun rz inbox => pure (if okOf e (fun j => Msg.part (inbox j) 0) then
        some (k e rz (fun j => Msg.part (inbox j) 1)) else none)))
    (c : ((liftNet (honestNet : NetAdversary hs C E)).State × (C.Party → Option ρ₀)) × World hs C)
    (z : ((liftNet (honestNet : NetAdversary hs C E)).State × (C.Party → Option α)) × World hs C)
    (hz : z ∈ support (cutPhase noCoalition (liftNet honestNet) (fuel + 1) prog c))
    (live : ∀ i, ∃ e, c.1.2 i = some e) (self : ∀ i e, c.1.2 i = some e → (ctxOf e).self = i)
    (extraSome : ∀ i e j, c.1.2 i = some e → j ≠ i → ∃ m, extraOf e j = some m)
    (okHonest : ∀ ent : C.Party → ρ₀, (∀ i, c.1.2 i = some (ent i)) → ∀ j (inbox : Mail C E),
      (∀ l, l ≠ j → inbox l = extraOf (ent l) j) → okOf (ent j) inbox)
    (ρ : ℕ) (label : ∀ i e, c.1.2 i = some e → labelOf e = ρ) (seeds : C.Term → Seed)
    (pairSeed : C.Pair → Seed)
    (keys : ∀ i e T, c.1.2 i = some e → i ∈ C.holders T → (ctxOf e).prss.term T = seeds T)
    (pairKeys : ∀ i e j (h : j ≠ i), c.1.2 i = some e →
      (ctxOf e).prss.pair j = pairSeed (C.pairOf i j (Ne.symm h))) :
    c.2 ≤ z.2 ∧ ∃ (rz : C.Party → PrssOutput C E) (inbox : C.Party → Mail C E),
      (∀ j e, c.1.2 j = some e → z.1.2 j = some (k e (rz j) (inbox j))) ∧
      (∀ T i j ei ej, c.1.2 i = some ei → c.1.2 j = some ej → i ∈ C.holders T →
        j ∈ C.holders T → ∀ g,
          reshareZ (hiddenHash real noCoalition) K (ctxOf ei) (vOf ei) count (rz i) (inbox i) T g =
            reshareZ (hiddenHash real noCoalition) K (ctxOf ej) (vOf ej) count (rz j) (inbox j) T g) ∧
      ∀ ent : C.Party → ρ₀, (∀ i, c.1.2 i = some (ent i)) → ∀ g < count,
        ∑ T, reshareZ (hiddenHash real noCoalition) K (ctxOf (ent (K.owner T)))
          (vOf (ent (K.owner T))) count (rz (K.owner T)) (inbox (K.owner T)) T g =
          ∑ i, vOf (ent i) g := by
  have honest : ∀ i : C.Party, i ∉ (noCoalition (C := C)).1 := fun i => by simp [noCoalition]
  let out := fun e => reshareExtraOut (hiddenHash real noCoalition) K (ctxOf e) (vOf e) count
    (extraOf e)
  let post := fun e rz (inbox : Mail C E) => (pure (if okOf e (fun j => Msg.part (inbox j) 0) then
    some (k e rz (fun j => Msg.part (inbox j) 1)) else none) :
      OracleComp (unifSpec + StreamWorld hs C) _)
  obtain ⟨le, rs, sent, -, locs, each⟩ := cutPhase_oneRound_facts (ρ := PrssOutput C E) noCoalition
    (fun e => checkDraws (hiddenHash real noCoalition) K (ctxOf e) 0 count (labelOf e))
    out post honest (liftNet honestNet) fuel prog (by exact hx) c z (by exact hz)
  let ent : C.Party → ρ₀ := fun i => Classical.choose (live i)
  have hent : ∀ i, c.1.2 i = some (ent i) := fun i => Classical.choose_spec (live i)
  have uniq : ∀ i e, c.1.2 i = some e → e = ent i := fun i e he =>
    Option.some.inj (he.symm.trans (hent i))
  let rz : C.Party → PrssOutput C E := fun i => (rs i).getD (fun _ _ => 0, fun _ _ => 0)
  have hrs : ∀ i, rs i = some (rz i) := by
    intro i
    obtain ⟨r, hr, -⟩ := locs i _ (hent i)
    simp [rz, hr]
  let raw : C.Party → Mail C E := entryInbox noCoalition
    (fun e => checkDraws (hiddenHash real noCoalition) K (ctxOf e) 0 count (labelOf e)) out post
    c.1.2 rs sent
  let inbox : C.Party → Mail C E := fun i j => Msg.part (raw i j) 1
  have settled : ∀ i, Settled z.2 (checkDraws (hiddenHash real noCoalition) K (ctxOf (ent i)) 0
      count (labelOf (ent i))) (rz i) := by
    intro i
    obtain ⟨r, hr, reached⟩ := locs i _ (hent i)
    obtain rfl : r = rz i := Option.some.inj (hr.symm.trans (hrs i))
    exact reached.settled (cachedOnly_checkDraws real K _ _ _ _)
  have selfE : ∀ i, (ctxOf (ent i)).self = i := fun i => self i _ (hent i)
  have rawH : ∀ i j, raw i j = out (ent j) (rz j) i := fun i j =>
    entryInbox_live noCoalition _ _ _ (honest j) (hent j) (hrs j)
  have partH : ∀ i j, j ≠ i → Msg.part (raw i j) 0 = extraOf (ent j) i ∧
      Msg.part (raw i j) 1 = reshareOut (hiddenHash real noCoalition) K (ctxOf (ent j))
        (vOf (ent j)) count (rz j) i := by
    intro i j h
    obtain ⟨m, hm⟩ := extraSome j (ent j) i (hent j) (Ne.symm h)
    rw [rawH]
    simp only [out, reshareExtraOut, hm, Option.map_some]
    refine ⟨rfl, ?_⟩
    cases reshareOut (hiddenHash real noCoalition) K (ctxOf (ent j)) (vOf (ent j)) count (rz j) i <;>
      rfl
  have inH : ∀ i j, j ≠ i → inbox i j = reshareOut (hiddenHash real noCoalition) K
      (ctxOf (ent j)) (vOf (ent j)) count (rz j) i := fun i j h => (partH i j h).2
  have terms : ∀ T i j, i ∈ C.holders T → j ∈ C.holders T → ∀ g < count,
      (rz i).1 T g = (rz j).1 T g := by
    intro T i j hi hj g _
    have hi' : (ctxOf (ent i)).self ∈ C.holders T := (selfE i).symm ▸ hi
    have hj' : (ctxOf (ent j)).self ∈ C.holders T := (selfE j).symm ▸ hj
    rw [checkDraws_term K _ _ _ _ _ _ _ (settled i) T hi', checkDraws_term K _ _ _ _ _ _ _
      (settled j) T hj', keys i _ T (hent i) hi, keys j _ T (hent j) hj, label i _ (hent i),
      label j _ (hent j)]
  have pairs : ∀ i j, i ≠ j → ∀ g < count, (rz i).2 j g = (rz j).2 i g := by
    intro i j hij g _
    have hj' : j ≠ (ctxOf (ent i)).self := (selfE i).symm ▸ Ne.symm hij
    have hi' : i ≠ (ctxOf (ent j)).self := (selfE j).symm ▸ hij
    rw [checkDraws_pair K _ _ _ _ _ _ _ (settled i) j hj', checkDraws_pair K _ _ _ _ _ _ _
      (settled j) i hi', pairKeys i _ j (Ne.symm hij) (hent i), pairKeys j _ i hij (hent j),
      label i _ (hent i), label j _ (hent j)]
    have e1 : C.pairOf (ctxOf (ent i)).self j (Ne.symm hj') = C.pairOf i j hij := by
      simp only [selfE]
    have e2 : C.pairOf (ctxOf (ent j)).self i (Ne.symm hi') = C.pairOf i j hij := by
      simp only [selfE]
      exact pairOf_comm' j i (Ne.symm hij)
    rw [e1, e2, pairOf_comm' j i (Ne.symm hij)]
  refine ⟨le, rz, inbox, fun j e he => ?_, fun T i j ei ej hi hj hiT hjT g => ?_,
    fun ent' hent' g hg => ?_⟩
  · obtain rfl := uniq j e he
    have noAbort : (C.parties.any fun l => Msg.isAbort (raw j l)) = false := by
      simp only [List.any_eq_false]
      intro l _
      rw [rawH]
      simp only [out, reshareExtraOut]
      cases extraOf (ent l) j <;> simp [Msg.isAbort]
    have ok : okOf (ent j) (fun l => Msg.part (raw j l) 0) :=
      okHonest ent hent j _ fun l hl => (partH j l hl).1
    have reached := (each j).2 _ _ (hent j) (hrs j) noAbort
    rw [reached.eq_of_settled (Settled.of_pure _ _)]
    exact ite_eq_left ok
  · obtain rfl := uniq i ei hi
    obtain rfl := uniq j ej hj
    exact reshareZ_same (hiddenHash real noCoalition) K (fun i => ctxOf (ent i))
      (fun i => vOf (ent i)) count rz inbox selfE inH terms T i j hiT hjT g
  · obtain rfl : ent' = ent := funext fun i => uniq i _ (hent' i)
    exact reshareZ_total (hiddenHash real noCoalition) K (fun i => ctxOf (ent i))
      (fun i => vOf (ent i)) count rz inbox selfE inH terms pairs g hg

end Round

end ThresholdLeanXmss.Mpc
