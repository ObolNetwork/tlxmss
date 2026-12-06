module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Masks.Hash
public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.ProgrammedWrites

/-! # Every honest part agrees on the two fixed tables -/

@[expose] public section

set_option autoImplicit false

noncomputable section

section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration.TopMask

section

section

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashInput HashOutput)
open OracleComp OracleSpec TopParts
open ThresholdLeanXmss.Tprf (lowHalf)
attribute [local instance] Classical.propDecidable
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {D : Coalition C} {E : Tables D} {w : SeedPriv C} (f : Cell D → HashOutput)
  (hn : C.n ≤ 32) (hc : E.charged = topDset D w) (hu : TopPlaceholders D w E.u)

include hn hc hu

private theorem seed_pure (T : C.Term) (x : Tsig.Point) :
    (markedHash E f).prf ((mergePriv D w (placePriv D E.u)).term T) x =
      pure ((valueHash E f).prf ((mergePriv D w (placePriv D E.u)).term T) x) := by
  rw [marked_prf]
  simp only [valueHash]
  by_cases h : Hidden D (.term T)
  · rw [prfCell_hidden hu T h]
    rfl
  · obtain ⟨he,ho⟩ := prfCell_open (enc := E.enc) hu T h x
    rw [he]
    simp [readCell,byteRead,hc,keyCell_not_mem_topDset D w hn ho]

private theorem pair_pure (p : C.Pair) (x : Tsig.Point) (m : Message) (J : C.Quorum) :
    (markedHash E f).mask ((mergePriv D w (placePriv D E.u)).pair p) x m J =
      pure ((valueHash E f).mask ((mergePriv D w (placePriv D E.u)).pair p) x m J) := by
  rw [marked_mask]
  simp only [valueHash]
  by_cases h : Hidden D (.pair p)
  · rw [maskCell_hidden hu p h]
    rfl
  · obtain ⟨he,ho⟩ := maskCell_open (enc := E.enc) hu p h x m J
    rw [he]
    simp [readCell,byteRead,hc,keyCell_not_mem_topDset D w hn ho]

omit hn hc hu in
private theorem mapM_values {m : Type → Type} [Monad m] [LawfulMonad m] {A B : Type} (k : A → m B)
    (v : A → B) : ∀ (l : List A), (∀ a ∈ l, k a = pure (v a)) → l.mapM k = pure (l.map v)
  | [], _ => rfl
  | a :: l,h => by
    rw [List.mapM_cons,h a List.mem_cons_self, pure_bind,mapM_values k v l (fun a ha => h a (List.mem_cons_of_mem _ ha))]
    simp

omit hn hc hu in
private theorem assigned_seed (d : Tsig.Dealer C) {T : C.Term} {J : C.Quorum} {i : C.Party}
    (hT : T ∈ Tsig.L J i) : (d.keys i).seed T = d.seeds T := by
  simp only [Tsig.L, Finset.mem_filter, Finset.mem_univ,true_and] at hT
  have hh : i ∈ C.holders T := Finset.mem_compl.2 (Finset.mem_sdiff.mp (Finset.mem_of_min hT)).2
  simp [Tsig.Dealer.keys,hh]

private theorem F_pure (seeds : C.Term → Seed) (hs : seeds = (mergePriv D w (placePriv D E.u)).term)
    (x : Tsig.Point) : Tsig.F (markedHash E f) seeds x = pure (Tsig.F (valueHash E f) seeds x).run := by
  unfold Tsig.F
  rw [mapM_values _ (fun T => ((valueHash E f).prf (seeds T) x).run) _ (fun T _ => hs ▸ seed_pure f hn hc hu T x)]
  simp only [pure_bind,Id.run_bind,Id.run_pure,List.idRun_mapM]

private theorem eval_pure (d : Tsig.Dealer C) (hs : d.seeds = (mergePriv D w (placePriv D E.u)).term)
    (hp : d.pairKeys = (mergePriv D w (placePriv D E.u)).pair) (i : C.Party) (J : C.Quorum)
    (x : Tsig.Point) (msg : Message) :
    Tsig.eval (markedHash E f) (d.keys i) i J x msg = pure (Tsig.eval (valueHash E f) (d.keys i) i J x msg).run := by
  let H := valueHash E f
  unfold Tsig.eval
  rw [mapM_values _ (fun T => (H.prf ((d.keys i).seed T) x).run) _ (fun T hT => ?_)]
  · simp only [pure_bind]
    rw [mapM_values _ (fun j => (H.mask ((d.keys i).pairKey j) x msg J).run) _ (fun j hj => ?_)]
    · simp only [pure_bind,Id.run_bind,Id.run_pure,List.idRun_mapM,H]
    · have hji : j ≠ i := (of_decide_eq_true (List.mem_filter.1 hj).2).2
      simp only [Tsig.Dealer.keys, hji, ↓reduceDIte,hp,H]
      exact pair_pure f hn hc hu _ _ _ _
  · rw [assigned_seed d (of_decide_eq_true (List.mem_filter.1 hT).2), hs]
    exact seed_pure f hn hc hu T x

end

section

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashOutput)
open OracleComp OracleSpec TopParts
open ThresholdLeanXmss.Tprf (lowHalf)
attribute [local instance] Classical.propDecidable
attribute [local instance] Tsig.digestAdd Tsig.digestZero Tsig.digestAddCommMonoid
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {D : Coalition C} {E : Tables D} {w : SeedPriv C}
  (hu : TopPlaceholders D w E.u) (d : Tsig.Dealer C) (hp : d.pairKeys = (mergePriv D w (placePriv D E.u)).pair)
  (out : Outside D) (f g : Columns (Slot D))

include hu hp in
private theorem pivot_value (a : Slot D) (m : Message) :
    ((valueHash E (assemble D out f)).mask ((d.keys a.val.2.2.2).pairKey (last D a.val.2.1))
      (padPoint a.val.1 a.val.2.2.1) m a.val.2.1).run = lowHalf (f (a,m)) := by
  have h := slot_ne D a
  have hk : (d.keys a.val.2.2.2).pairKey (last D a.val.2.1) =
      (mergePriv D w (placePriv D E.u)).pair (pair D a) := by
    simp [Tsig.Dealer.keys, h.symm, hp,pair]
  simp only [valueHash,hk,maskCell_hidden hu _ (pair_hidden D a),Sum.elim_inr,Id.run]
  exact congrArg lowHalf (assemble_column D out f (a,m))

include hu hp in
private theorem other_value {i j : C.Party} (hij : i ≠ j) (J : C.Quorum) (x : Tsig.Point) (m : Message)
    (hother : i ∈ D.1 ∨ (i ≠ last D J ∧ j ≠ last D J)) :
    (valueHash E (assemble D out f)).mask ((d.keys i).pairKey j) x m J =
      (valueHash E (assemble D out g)).mask ((d.keys i).pairKey j) x m J := by
  let p := C.pairOf i j hij
  have hk : (d.keys i).pairKey j = (mergePriv D w (placePriv D E.u)).pair p := by
    simp [Tsig.Dealer.keys,hij.symm,hp,p]
  simp only [valueHash,hk]
  by_cases hh : Hidden D (.pair p)
  · rw [maskCell_hidden hu _ hh]
    let y : Cell D := ⟨(⟨.pair p,hh⟩,.inr (x,m,J)),trivial⟩
    have hy : y ∉ Set.range (column D) := by
      rintro ⟨⟨a,msg⟩,he⟩
      have eqn := congrArg (fun z : Cell D => (z.1.1.1,z.1.2)) he
      simp only [column,y,Prod.mk.injEq,KeyName.pair.injEq,Sum.inr.injEq] at eqn
      obtain ⟨hpair,_,_,hJ⟩ := eqn
      rcases hother with hc | ⟨hi,hj⟩
      · by_cases h : i < j <;> simp [Hidden,p,Committee.pairOf,h,hc] at hh
      · rcases Signing.coupleProgrammed_pairOf_eq (slot_ne D a) hij hpair with h | h
        · exact hj (h.2.symm.trans (congrArg (last D) hJ))
        · exact hi (h.2.symm.trans (congrArg (last D) hJ))
    exact congrArg lowHalf ((assemble_other D out f hy).trans (assemble_other D out g hy).symm)
  · rw [(maskCell_open (enc := E.enc) hu p hh x m J).1]
    rfl

/-- The term sum and the masks of the other pairs at the locked root.
The table used here has zero in every column with the last honest operator. -/
def offset (E : Tables D) (out : Outside D) (d : Tsig.Dealer C) (root : Fin (2 ^ LAYER_HEIGHT) → Digest)
    (a : Slot D) : Digest :=
  let ⟨b,J,c,i⟩ := a.val
  let H := valueHash E (assemble D out (fun _ => 0))
  let x := padPoint b c
  (∑ T ∈ Tsig.L J i, (H.prf ((d.keys i).seed T) x).run) +
    ∑ j ∈ (Finset.univ.filter fun j => j ∈ J.1 ∧ j ≠ i).erase (last D J),
      (H.mask ((d.keys i).pairKey j) x (rootMessage (root b)) J).run

include hu hp in
private theorem eval_offset (root : Fin (2 ^ LAYER_HEIGHT) → Digest) (a : Slot D) :
    (Tsig.eval (valueHash E (assemble D out f)) (d.keys a.val.2.2.2) a.val.2.2.2 a.val.2.1
        (padPoint a.val.1 a.val.2.2.1) (rootMessage (root a.val.1))).run =
      Tsig.xor (offset E out d root a) (lowHalf (f (a,rootMessage (root a.val.1)))) := by
  let J := a.val.2.1
  let i := a.val.2.2.2
  let x := padPoint a.val.1 a.val.2.2.1
  let m := rootMessage (root a.val.1)
  let H := valueHash E (assemble D out f)
  let H₀ := valueHash E (assemble D out (fun _ => 0))
  let S := Finset.univ.filter fun j => j ∈ J.1 ∧ j ≠ i
  have hl := List.mem_of_getLast? (last_eq D J)
  have hlS : last D J ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _,
    (of_decide_eq_true (List.mem_filter.1 hl).2).1, (slot_ne D a).symm⟩
  have hrest : ∑ j ∈ S.erase (last D J), (H.mask ((d.keys i).pairKey j) x m J).run =
      ∑ j ∈ S.erase (last D J), (H₀.mask ((d.keys i).pairKey j) x m J).run := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_erase.mp hj
    exact other_value hu d hp out f (fun _ => 0) (Finset.mem_filter.mp hj'.2).2.2.symm J x m
      (Or.inr ⟨slot_ne D a,hj'.1⟩)
  have hterms := (value_agree E out f (fun _ => 0)).prf
  rw [Tsig.eval_run, Tsig.xor_eq_add]
  change (_ + ∑ j ∈ S, (H.mask ((d.keys i).pairKey j) x m J).run) = _
  rw [← Finset.sum_erase_add S _ hlS,hrest, pivot_value hu d hp out f a m]
  unfold offset
  rw [hterms]
  exact (add_assoc _ _ _).symm

end

end

section

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashOutput)
open OracleComp OracleSpec TopParts
open ThresholdLeanXmss.Tprf (lowHalf)
attribute [local instance] Classical.propDecidable
attribute [local instance] Tsig.digestAdd Tsig.digestZero Tsig.digestAddCommMonoid
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {D : Coalition C}

/-- With the real parts as pads, the simulator reconstructs the real last part. -/
private theorem simulated_real (H : Tsig.Hash C Id) (d : Tsig.Dealer C) (J : C.Quorum) (root : Digest)
    (x : Tsig.Point) (i : C.Party) (hi : i ∉ D.1) (hiJ : i ∈ J.1) :
    let r := fun j => (Tsig.eval H (d.keys j) j J x (rootMessage root)).run
    (topSimulatedPart H D (coalitionKeys D d) J root r (Tsig.F H d.seeds x).run i x).run = r i := by
  intro r
  let sim := fun j => (topSimulatedPart H D (coalitionKeys D d) J root r (Tsig.F H d.seeds x).run j x).run
  let all := fun j => if j ∈ D.1 then coalitionPart H (coalitionKeys D d) J root x j else sim j
  have same (j : C.Party) (hj : j ≠ last D J) : all j = r j := by
    by_cases hc : j ∈ D.1
    · simp [all,coalitionPart,coalitionKeys,hc,r]
    · simp [all,sim,topSimulatedPart,last_eq D J,hj,hc]
  by_cases h : i = last D J
  · have sumEq : ∑ j ∈ J.1, all j = ∑ j ∈ J.1, r j := by
      rw [← Tsig.combine_eq, ← Tsig.combine_eq]
      exact (topSimulatedParts_combine H D (coalitionKeys D d) J root r _ x).trans (Tsig.combine_eval H d J x _).symm
    have rest : ∑ j ∈ J.1.erase i, all j = ∑ j ∈ J.1.erase i, r j :=
      Finset.sum_congr rfl fun j hj => same j (h ▸ (Finset.mem_erase.mp hj).1)
    rw [← Finset.add_sum_erase _ all hiJ, ← Finset.add_sum_erase _ r hiJ, rest] at sumEq
    have cancel := congrArg (fun v => v + ∑ j ∈ J.1.erase i, r j) sumEq
    simpa only [add_assoc,Tsig.add_self,add_zero,all,hi,ite_false,sim] using cancel
  · simpa only [all,hi,ite_false,sim] using same i h

variable {E : Tables D} {w : SeedPriv C} (hn : C.n ≤ 32) (hc : E.charged = topDset D w)
  (hu : TopPlaceholders D w E.u) (d : Tsig.Dealer C) (hs : d.seeds = (mergePriv D w (placePriv D E.u)).term)
  (hp : d.pairKeys = (mergePriv D w (placePriv D E.u)).pair)
  (out : Outside D) (f : Columns (Slot D)) (root : Fin (2 ^ LAYER_HEIGHT) → Digest)

/-- The eager columns for the simulated run, given the remaining cells and the locked roots. -/
def permuted (E : Tables D) (d : Tsig.Dealer C) (out : Outside D) (root : Fin (2 ^ LAYER_HEIGHT) → Digest)
    (f : Columns (Slot D)) : Columns (Slot D) :=
  shift (offset E out d root) (swap (fun a : Slot D => root a.val.1) f)

/-- The permutation of the mask columns preserves their uniform distribution at fixed roots. -/
theorem permuted_uniform :
    permuted E d out root <$> ($ᵗ (Columns (Slot D)) : ProbComp _) =ᵈ ($ᵗ (Columns (Slot D))) := by
  have h := (swapLaw (I := Slot D) (fun a => root a.val.1)).map (shift (offset E out d root))
  rw [Functor.map_map] at h
  exact h.trans (shiftLaw _)

include hu hp hn hc in
private theorem pad_eq_eval (a : Slot D) :
    (markedHash E (assemble D out (permuted E d out root f))).mask
      ((d.keys a.val.2.2.2).pairKey (last D a.val.2.1)) (padPoint a.val.1 a.val.2.2.1) ⟨0,0,1,0⟩ a.val.2.1 =
      pure (Tsig.eval (valueHash E (assemble D out f)) (d.keys a.val.2.2.2) a.val.2.2.2 a.val.2.1
        (padPoint a.val.1 a.val.2.2.1) (rootMessage (root a.val.1))).run := by
  let g := permuted E d out root f
  have hk : (d.keys a.val.2.2.2).pairKey (last D a.val.2.1) = (mergePriv D w (placePriv D E.u)).pair (pair D a) := by
    simp [Tsig.Dealer.keys,(slot_ne D a).symm,pair,hp]
  have e := pair_pure (assemble D out g) hn hc hu (pair D a) (padPoint a.val.1 a.val.2.2.1)
    (⟨0,0,1,0⟩ : Message) a.val.2.1
  rw [← hk] at e
  refine e.trans (congrArg pure ?_)
  exact (pivot_value hu d hp out g a _).trans ((shifted_pad _ _ f a).trans (eval_offset hu d hp out f root a).symm)

include hn hc hu hs hp in
private theorem known_eq (g : Columns (Slot D)) (J : C.Quorum) (r : Digest) (x : Tsig.Point) :
    coalitionParts (markedHash E (assemble D out g)) D (coalitionKeys D d) J r x =
      pure (coalitionParts (valueHash E (assemble D out f)) D (coalitionKeys D d) J r x).run := by
  unfold coalitionParts
  rw [List.idRun_mapM]
  apply mapM_values
  intro j hj
  have hcor : j ∈ D.1 := (of_decide_eq_true (List.mem_filter.1 hj).2).2
  simp only [coalitionKeys,hcor,ite_true]
  rw [eval_pure _ hn hc hu d hs hp]
  apply congrArg pure
  rw [Tsig.eval_run,Tsig.eval_run,(value_agree E out g f).prf]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun k hk => ?_)
  exact other_value hu d hp out g f (Finset.mem_filter.mp hk).2.2.symm J x _ (Or.inl hcor)

include hn hc hu hs hp in
/-- The real part at a locked root equals the lazy part on the permuted columns. -/
theorem part_eq (st : Tsig.SignerState C) (hd : st.dealer = d) (i : C.Party) (J : C.Quorum)
    (hi : i ∉ D.1) (hiJ : i ∈ J.1) (b : Fin (2 ^ LAYER_HEIGHT)) (tree : Tsig.BottomTree)
    (hr : tree.root = root b) (c : Option (Fin V × Fin CHAIN_LENGTH)) :
    realTopPart (markedHash E (assemble D out f)) st i J b tree (padPoint b c) =
      lazyPart (markedHash E (assemble D out (permuted E d out root f))) D st i J b tree (padPoint b c) := by
  let g := permuted E d out root f
  let H := valueHash E (assemble D out f)
  let x := padPoint b c
  let r := fun j => (Tsig.eval H (d.keys j) j J x (rootMessage (root b))).run
  have hmem : i ∈ honestSigners D J := List.mem_filter.2 ⟨List.mem_finRange _, by simp [hi,hiJ]⟩
  unfold realTopPart lazyPart
  rw [hd,hr,eval_pure _ hn hc hu d hs hp,last_eq D J]
  by_cases hil : i = last D J
  · simp only [hil,ite_true,dealerTarget,hd, F_pure _ hn hc hu _ hs, pure_bind]
    rw [known_eq hn hc hu d hs hp out f g]
    simp only [pure_bind]
    change pure (r (last D J)) = (do
      let ps ← (honestSigners D J).dropLast.mapM fun j =>
        (markedHash E (assemble D out g)).mask ((d.keys j).pairKey (last D J)) x ⟨0,0,1,0⟩ J
      pure (((coalitionParts H D (coalitionKeys D d) J (root b) x).run ++ ps).foldl Tsig.xor
        (Tsig.F (valueHash E (assemble D out g)) d.seeds x).run))
    rw [mapM_values _ r _ (fun j hj => pad_eq_eval hn hc hu d hp out f root ⟨(b,J,c,j),hj⟩), pure_bind]
    have hF : Tsig.F (valueHash E (assemble D out g)) d.seeds x = Tsig.F H d.seeds x := by
      simp only [Tsig.F,(value_agree E out g f).prf,H]
    rw [hF]
    apply congrArg pure
    have hsim := simulated_real H d J (root b) x i hi hiJ
    rw [hil] at hsim
    simpa only [topSimulatedPart,last_eq D J,ite_true,Id.run_bind,Id.run_pure] using hsim.symm
  · simp only [hil,ite_false]
    exact (pad_eq_eval hn hc hu d hp out f root ⟨(b,J,c,i),mem_dropLast_of_ne (last_eq D J) hmem hil⟩).symm

end

end ThresholdLeanXmss.Dkg.TreeGeneration.TopMask

end
