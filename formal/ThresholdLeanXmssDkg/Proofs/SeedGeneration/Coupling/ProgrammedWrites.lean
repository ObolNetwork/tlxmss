module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.ProgrammedSplit

/-!
# The writes of `programKeys` are lazy draws
In the table world, `programKeys` writes the parameter, one seed per term and one key per pair.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.Hash.Keccak (Lanes2 Lanes4)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {C : Committee}

section Writes

/-- The write of `g p.2` at the cell `p.1` for an entry `p`, and no write for no entry. -/
private def coupleProgrammedWriteSome {K : Type} (g : K → HashOutput) (c : HashSpec.QueryCache) :
    Option (HashInput × K) → HashSpec.QueryCache
  | some p => coupleProgrammedWrite p.1 (g p.2) c
  | none => c

private theorem coupleProgrammed_foldl_filterMap {γ K : Type} (o : γ → Option (HashInput × K))
    (g : K → HashOutput) :
    ∀ (l : List γ) (c : HashSpec.QueryCache),
      l.foldl (fun c a => coupleProgrammedWriteSome g c (o a)) c = coupleProgrammedWrites (l.filterMap o) g c
  | [], _ => rfl
  | a :: l, c => by
    rw [List.foldl_cons, List.filterMap_cons, coupleProgrammed_foldl_filterMap o g l]
    cases o a <;> rfl

private theorem coupleProgrammed_foldl_flatMap {γ K : Type} (F : γ → List (HashInput × K)) (g : K → HashOutput) :
    ∀ (l : List γ) (c : HashSpec.QueryCache),
      l.foldl (fun c a => coupleProgrammedWrites (F a) g c) c = coupleProgrammedWrites (l.flatMap F) g c
  | [], _ => rfl
  | a :: l, c => by
    rw [List.foldl_cons, List.flatMap_cons, coupleProgrammed_foldl_flatMap F g l]
    exact (List.foldl_append ..).symm

end Writes

section Table

private theorem coupleProgrammed_tableWorld_foldl {γ : Type} (cache : HashSpec.QueryCache)
    (f : TableState C → γ → TableState C) (op : γ → HashSpec.QueryCache → HashSpec.QueryCache)
    (hf : ∀ s a, tableWorld cache (f s a) = (op a (tableWorld cache s).1, s.streams)) :
    ∀ (l : List γ) (s : TableState C),
      tableWorld cache (l.foldl f s) = (l.foldl (fun c a => op a c) (tableWorld cache s).1, s.streams)
  | [], _ => rfl
  | a :: l, s => by
    have hs : (f s a).streams = s.streams := by
      have := congrArg Prod.snd (hf s a)
      simpa only [tableWorld_snd] using this
    rw [List.foldl_cons, coupleProgrammed_tableWorld_foldl cache f op hf l (f s a), hf s a, hs]
    rfl

variable (aes : Aes)

private theorem coupleProgrammed_tableWorld_writeDerived (cache : HashSpec.QueryCache) (s : TableState C)
    (phase : Phase) (kind : KeyKind) (parts : List Seed) (value : Seed) :
    tableWorld cache ((byteWorld (C := C) aes).writeDerived s phase kind parts value) =
      (coupleProgrammedWrite (deriveBytes phase kind parts) (outputOfSeed value) (tableWorld cache s).1,
        s.streams) := by
  have hx : ∃ q : SetupQuery C, setupBytes q = deriveBytes phase kind parts :=
    ⟨.derive phase kind parts, rfl⟩
  show tableWorld cache (writeTable s phase kind parts value) = _
  unfold writeTable coupleProgrammedWrite
  dsimp only
  rw [tableWorld_setup hx]
  cases hs : s.table (deriveBytes phase kind parts) with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    exact tableWorld_cacheTable hx _
  | some u =>
    simp only [Option.isSome_some, ↓reduceIte, reduceCtorEq]
    rfl

end Table

section Program

variable (aes : Aes) (D : Coalition C)

/-- The first honest operator of a set, as `programKeys` chooses it. -/
def coupleProgrammedFirstHonest (S : Finset C.Party) : C.Party :=
  (C.parties.find? fun i => i ∈ S ∧ i ∉ D.1).getD (firstParty C)

variable (view : C.Party → C.Party → Parts C)

/-- The cell of the parameter that `programKeys` writes. -/
private def coupleProgrammedParamCell : HashInput :=
  deriveBytes .seedGen .parameter
    (C.parties.map fun j => (view (coupleProgrammedFirstHonest D Finset.univ) j).parameter)

/-- The cell of the seed of term `T` that `programKeys` writes, if an operator of the coalition
holds `T`. -/
private def coupleProgrammedTermCell (T : C.Term) : Option (HashInput × C.Term) :=
  (C.parties.find? fun j => j ∈ D.1 ∧ j ∈ C.holders T).map fun _ =>
    (deriveBytes .seedGen .term ((C.parties.filter (· ∈ C.holders T)).map fun k =>
      (view (coupleProgrammedFirstHonest D (C.holders T)) k).term T), T)

/-- The cell of the pair key of `i` and `j` that `programKeys` writes, if `j` is in the coalition
and `i` is not. -/
def coupleProgrammedPairCell (j i : C.Party) : Option (HashInput × C.Pair) :=
  if h : j ∈ D.1 ∧ i ∉ D.1 then
    some (deriveBytes .seedGen .pair
      [(view i (C.pairOf i j (fun e => h.2 (e ▸ h.1))).1.1).pair
        (C.pairOf i j (fun e => h.2 (e ▸ h.1))).1.2,
       (view i (C.pairOf i j (fun e => h.2 (e ▸ h.1))).1.2).pair
        (C.pairOf i j (fun e => h.2 (e ▸ h.1))).1.1],
      C.pairOf i j (fun e => h.2 (e ▸ h.1)))
  else none

/-- The cells of the seeds of the terms that `programKeys` writes. -/
private def coupleProgrammedTermCells : List (HashInput × C.Term) := C.terms.filterMap (coupleProgrammedTermCell D view)

/-- The cells of the pair keys that `programKeys` writes. -/
private def coupleProgrammedPairCells : List (HashInput × C.Pair) :=
  C.parties.flatMap fun j => C.parties.filterMap (coupleProgrammedPairCell D view j)

variable (corrupt : C.Party → Option (Tsig.Keys C))

/-- One step of `programKeys` on the terms. -/
def coupleProgrammedTermStep (s : TableState C) (T : C.Term) : TableState C :=
  match C.parties.find? fun j => j ∈ D.1 ∧ j ∈ C.holders T with
  | some j => (byteWorld aes).writeDerived s .seedGen .term
      ((C.parties.filter (· ∈ C.holders T)).map fun k =>
        (view (coupleProgrammedFirstHonest D (C.holders T)) k).term T)
      (((corrupt j).map (·.seed T)).getD zeroSeed)
  | none => s

/-- One step of `programKeys` on the pairs. -/
def coupleProgrammedPairStep (j : C.Party) (s : TableState C) (i : C.Party) : TableState C :=
  if h : j ∈ D.1 ∧ i ∉ D.1 then
    let p := C.pairOf i j (fun e => h.2 (e ▸ h.1))
    (byteWorld aes).writeDerived s .seedGen .pair [(view i p.1.1).pair p.1.2, (view i p.1.2).pair p.1.1]
      (((corrupt j).map (·.pairKey i)).getD zeroSeed)
  else s

/-- Programming writes the parameter, then the known term seeds and the pair keys selected from
the views. -/
theorem coupleProgrammed_programKeys_eq (publicParam : PublicParam) (high : Seed) (s : TableState C) :
    programKeys (byteWorld aes) D publicParam corrupt high view s =
      C.parties.foldl (fun s j => C.parties.foldl (coupleProgrammedPairStep aes D view corrupt j) s)
        (C.terms.foldl (coupleProgrammedTermStep aes D view corrupt)
          ((byteWorld aes).writeDerived s .seedGen .parameter
            (C.parties.map fun j => (view (coupleProgrammedFirstHonest D Finset.univ) j).parameter)
            ⟨publicParam.lo, publicParam.hi, high.w2, high.w3⟩)) :=
  rfl

end Program

section Values

/-- The byte oracle answer that encodes the supplied seed. -/
private def coupleProgrammedEnc (x : BitVec 256) : HashOutput := outputOfSeed (Tsig.lanes4 x)

/-- The answer at the cell of the parameter, from `P` and the high half of `high`. -/
private def coupleProgrammedParamValue (publicParam : BitVec 128) (high : BitVec 256) : HashOutput :=
  outputOfSeed ⟨(Tsig.lanes2 publicParam).lo, (Tsig.lanes2 publicParam).hi, (Tsig.lanes4 high).w2,
    (Tsig.lanes4 high).w3⟩

/-- Equal unordered pairs have the same endpoints in either order. -/
theorem coupleProgrammed_pairOf_eq {i j i' j' : C.Party} (h : i ≠ j) (h' : i' ≠ j')
    (e : C.pairOf i j h = C.pairOf i' j' h') : (i = i' ∧ j = j') ∨ (i = j' ∧ j = i') := by
  unfold Committee.pairOf at e
  split_ifs at e <;> simp only [Subtype.mk.injEq, Prod.mk.injEq] at e <;> tauto

private theorem coupleProgrammed_outputOfSeed_injective : Function.Injective (outputOfSeed : Seed → HashOutput) := by
  intro a b h
  unfold outputOfSeed at h
  exact Hash.Keccak.Lanes4.bytes_injective (Hash.Keccak.digestEquiv.symm.injective h)

private theorem coupleProgrammedEnc_uniform :
    (coupleProgrammedEnc <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))) =ᵈ
      ($ᵗ HashOutput : ProbComp HashOutput) :=
  SampleableType.map_uniformSample_evalDistEq_of_bijective
    (Finite.injective_iff_bijective.1 fun _ _ h =>
      lanes4_injective' (coupleProgrammed_outputOfSeed_injective h))

/-- The answer at the cell of the parameter and the low half of `high`. -/
private def coupleProgrammedParamSplit (x : BitVec 128 × BitVec 256) : HashOutput × BitVec 128 :=
  (coupleProgrammedParamValue x.1 x.2,
    (Equiv.ofBijective Tsig.lanes2 HashSig.ofDigestLanes_bijective).symm
      ⟨(Tsig.lanes4 x.2).w0, (Tsig.lanes4 x.2).w1⟩)

private theorem coupleProgrammedParamSplit_bijective : Function.Bijective coupleProgrammedParamSplit := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y e => ?_, ?_⟩
  swap
  · simp only [Fintype.card_prod, Fintype.card_bitVec]
    show (2 : ℕ) ^ 128 * 2 ^ 256 = 2 ^ 256 * 2 ^ 128
    ring
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  have e1 := coupleProgrammed_outputOfSeed_injective e1
  have e2 := (Equiv.ofBijective Tsig.lanes2 HashSig.ofDigestLanes_bijective).symm.injective e2
  simp only [Lanes4.mk.injEq] at e1
  simp only [Lanes2.mk.injEq] at e2
  obtain ⟨a0, a1, a2, a3⟩ := e1
  obtain ⟨b0, b1⟩ := e2
  have hp : Tsig.lanes2 x.1 = Tsig.lanes2 y.1 := by
    show (⟨(Tsig.lanes2 x.1).lo, (Tsig.lanes2 x.1).hi⟩ : Lanes2) = ⟨(Tsig.lanes2 y.1).lo, (Tsig.lanes2 y.1).hi⟩
    rw [a0, a1]
  have hh : Tsig.lanes4 x.2 = Tsig.lanes4 y.2 := by
    show (⟨(Tsig.lanes4 x.2).w0, (Tsig.lanes4 x.2).w1, (Tsig.lanes4 x.2).w2, (Tsig.lanes4 x.2).w3⟩ :
      Lanes4) = ⟨(Tsig.lanes4 y.2).w0, (Tsig.lanes4 y.2).w1, (Tsig.lanes4 y.2).w2, (Tsig.lanes4 y.2).w3⟩
    rw [b0, b1, a2, a3]
  exact Prod.ext (HashSig.ofDigestLanes_bijective.1 hp) (lanes4_injective' hh)

/-- The answer at the cell of the parameter is uniform. -/
private theorem coupleProgrammedParamValue_uniform :
    (($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun publicParam =>
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun high =>
        (pure (coupleProgrammedParamValue publicParam high) : ProbComp HashOutput)) =ᵈ
      ($ᵗ HashOutput : ProbComp HashOutput) := by
  have hsplit := SampleableType.map_uniformSample_evalDistEq_of_bijective coupleProgrammedParamSplit_bijective
  calc (($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun publicParam =>
        ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun high =>
          (pure (coupleProgrammedParamValue publicParam high) : ProbComp HashOutput))
      =ᵈ ((($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun a =>
          ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun b => pure (a, b)) >>= fun x =>
            (pure (coupleProgrammedParamSplit x).1 : ProbComp HashOutput)) := by
        simp only [bind_assoc, pure_bind, coupleProgrammedParamSplit]
        exact EvalDistEq.rfl
    _ =ᵈ (($ᵗ (BitVec 128 × BitVec 256) : ProbComp _) >>= fun x =>
          (pure (coupleProgrammedParamSplit x).1 : ProbComp HashOutput)) :=
        EvalDistEq.bind_left uniformSample_prod_evalDistEq.symm _
    _ =ᵈ ((coupleProgrammedParamSplit <$> ($ᵗ (BitVec 128 × BitVec 256) : ProbComp _)) >>= fun z =>
          (pure z.1 : ProbComp HashOutput)) := by
        rw [bind_map_left]
    _ =ᵈ (($ᵗ (HashOutput × BitVec 128) : ProbComp _) >>= fun z =>
          (pure z.1 : ProbComp HashOutput)) :=
        EvalDistEq.bind_left hsplit _
    _ =ᵈ ((($ᵗ HashOutput : ProbComp HashOutput) >>= fun a =>
          ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun b => pure (a, b)) >>= fun z =>
            (pure z.1 : ProbComp HashOutput)) :=
        EvalDistEq.bind_left uniformSample_prod_evalDistEq _
    _ =ᵈ (($ᵗ HashOutput : ProbComp HashOutput) >>= fun a =>
          ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun _ => (pure a : ProbComp HashOutput)) := by
        simp only [bind_assoc, pure_bind]
        exact EvalDistEq.rfl
    _ =ᵈ (($ᵗ HashOutput : ProbComp HashOutput) >>= fun a => (pure a : ProbComp HashOutput)) :=
        EvalDistEq.bind_right _ fun a => OracleComp.EvalDistEq.bind_const _ _
    _ =ᵈ ($ᵗ HashOutput : ProbComp HashOutput) := by
        rw [bind_pure]

end Values

section Dealt

variable (aes : Aes) (D : Coalition C) (view : C.Party → C.Party → Parts C)
  (publicParam : BitVec 128) (seeds : C.Term → BitVec 256) (pairs : C.Pair → BitVec 256)

private theorem coupleProgrammed_tableWorld_termStep (cache : HashSpec.QueryCache) (s : TableState C)
    (T : C.Term) :
    tableWorld cache (coupleProgrammedTermStep aes D view
        (coalitionKeys D (coupleProgrammedDealer publicParam seeds pairs)) s T) =
      (coupleProgrammedWriteSome (fun T => coupleProgrammedEnc (seeds T)) (tableWorld cache s).1
        (coupleProgrammedTermCell D view T), s.streams) := by
  unfold coupleProgrammedTermStep coupleProgrammedTermCell
  cases hf : C.parties.find? (fun j => decide (j ∈ D.1 ∧ j ∈ C.holders T)) with
  | none => rfl
  | some j =>
    have hj0 := List.find?_some hf
    have hj : j ∈ D.1 ∧ j ∈ C.holders T := of_decide_eq_true hj0
    simp only [Option.map_some, coupleProgrammedWriteSome]
    rw [coupleProgrammed_tableWorld_writeDerived]
    simp only [coalitionKeys, hj.1, ↓reduceIte, Option.map_some, Option.getD_some, Tsig.Dealer.keys,
      hj.2, coupleProgrammedDealer, coupleProgrammedEnc]

private theorem coupleProgrammed_tableWorld_pairStep (cache : HashSpec.QueryCache) (j : C.Party)
    (s : TableState C) (i : C.Party) :
    tableWorld cache (coupleProgrammedPairStep aes D view
        (coalitionKeys D (coupleProgrammedDealer publicParam seeds pairs)) j s i) =
      (coupleProgrammedWriteSome (fun p => coupleProgrammedEnc (pairs p)) (tableWorld cache s).1
        (coupleProgrammedPairCell D view j i), s.streams) := by
  unfold coupleProgrammedPairStep coupleProgrammedPairCell
  by_cases hc : j ∈ D.1 ∧ i ∉ D.1
  · rw [dite_eq_left hc, dite_eq_left hc]
    simp only [coupleProgrammedWriteSome]
    rw [coupleProgrammed_tableWorld_writeDerived]
    have hij : i ≠ j := fun e => hc.2 (e ▸ hc.1)
    simp only [coalitionKeys, hc.1, ↓reduceIte, Option.map_some, Option.getD_some, Tsig.Dealer.keys,
      hij, ↓reduceDIte, coupleProgrammedDealer, coupleProgrammedEnc]
    exact congrArg (fun p => (coupleProgrammedWrite _ (outputOfSeed (Tsig.lanes4 (pairs p)))
      (tableWorld cache s).1, s.streams)) (pairOf_comm i j hij).symm
  · rw [dite_eq_right hc, dite_eq_right hc]
    rfl

/-- On the world of the tables, `programKeys` with the programmed dealer is the write of the
parameter, then the writes of the seeds and then the writes of the pair keys. -/
private theorem coupleProgrammed_tableWorld_programKeys (high : BitVec 256) (s : TableState C)
    (cache : HashSpec.QueryCache) :
    tableWorld cache (programKeys (byteWorld aes) D (Tsig.lanes2 publicParam)
        (coalitionKeys D (coupleProgrammedDealer publicParam seeds pairs)) (Tsig.lanes4 high) view s) =
      (coupleProgrammedWrites (coupleProgrammedPairCells D view) (fun p => coupleProgrammedEnc (pairs p))
        (coupleProgrammedWrites (coupleProgrammedTermCells D view) (fun T => coupleProgrammedEnc (seeds T))
          (coupleProgrammedWrite (coupleProgrammedParamCell D view) (coupleProgrammedParamValue publicParam high)
            (tableWorld cache s).1)), s.streams) := by
  rw [coupleProgrammed_programKeys_eq]
  have hpair := fun (s' : TableState C) (j : C.Party) =>
    coupleProgrammed_tableWorld_foldl cache (coupleProgrammedPairStep aes D view
      (coalitionKeys D (coupleProgrammedDealer publicParam seeds pairs)) j)
      (fun i c => coupleProgrammedWriteSome (fun p => coupleProgrammedEnc (pairs p)) c
        (coupleProgrammedPairCell D view j i))
      (coupleProgrammed_tableWorld_pairStep aes D view publicParam seeds pairs cache j) C.parties s'
  have hterm := coupleProgrammed_tableWorld_foldl cache (coupleProgrammedTermStep aes D view
      (coalitionKeys D (coupleProgrammedDealer publicParam seeds pairs)))
      (fun T c => coupleProgrammedWriteSome (fun T => coupleProgrammedEnc (seeds T)) c
        (coupleProgrammedTermCell D view T))
      (coupleProgrammed_tableWorld_termStep aes D view publicParam seeds pairs cache)
  rw [coupleProgrammed_tableWorld_foldl cache _ (fun j c => C.parties.foldl (fun c i =>
    coupleProgrammedWriteSome (fun p => coupleProgrammedEnc (pairs p)) c (coupleProgrammedPairCell D view j i)) c)
    hpair, hterm, coupleProgrammed_tableWorld_writeDerived]
  have hstreams := congrArg Prod.snd (hterm C.terms ((byteWorld aes).writeDerived s .seedGen
    .parameter (C.parties.map fun j => (view (coupleProgrammedFirstHonest D Finset.univ) j).parameter)
    ⟨(Tsig.lanes2 publicParam).lo, (Tsig.lanes2 publicParam).hi, (Tsig.lanes4 high).w2,
      (Tsig.lanes4 high).w3⟩))
  have hparam := congrArg Prod.snd (coupleProgrammed_tableWorld_writeDerived aes cache s .seedGen
    .parameter (C.parties.map fun j => (view (coupleProgrammedFirstHonest D Finset.univ) j).parameter)
    ⟨(Tsig.lanes2 publicParam).lo, (Tsig.lanes2 publicParam).hi, (Tsig.lanes4 high).w2,
      (Tsig.lanes4 high).w3⟩)
  simp only [tableWorld_snd] at hstreams hparam
  rw [hstreams, hparam]
  simp only [coupleProgrammed_foldl_filterMap, coupleProgrammed_foldl_flatMap]
  rfl

private theorem coupleProgrammedTermCells_nodup : ((coupleProgrammedTermCells D view).map Prod.snd).Nodup := by
  unfold coupleProgrammedTermCells
  rw [List.map_filterMap]
  refine List.Nodup.filterMap (fun a a' b ha ha' => ?_) (Finset.nodup_toList _)
  simp only [coupleProgrammedTermCell, Option.map_map, Option.mem_def, Option.map_eq_some_iff,
    Function.comp_apply] at ha ha'
  obtain ⟨_, _, rfl⟩ := ha
  obtain ⟨_, _, e⟩ := ha'
  exact e.symm

private theorem coupleProgrammed_mem_pairCell {j i : C.Party} {b : C.Pair}
    (hb : b ∈ (coupleProgrammedPairCell D view j i).map Prod.snd) :
    ∃ h : j ∈ D.1 ∧ i ∉ D.1, b = C.pairOf i j (fun e => h.2 (e ▸ h.1)) := by
  unfold coupleProgrammedPairCell at hb
  by_cases hc : j ∈ D.1 ∧ i ∉ D.1
  · rw [dite_eq_left hc] at hb
    simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hb
    exact ⟨hc, hb.symm⟩
  · rw [dite_eq_right hc] at hb
    simp at hb

private theorem coupleProgrammedPairCells_nodup : ((coupleProgrammedPairCells D view).map Prod.snd).Nodup := by
  unfold coupleProgrammedPairCells
  rw [List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun j _ => ?_, ?_⟩
  · rw [List.map_filterMap]
    refine List.Nodup.filterMap (fun a a' b ha ha' => ?_) (List.nodup_finRange _)
    obtain ⟨h, rfl⟩ := coupleProgrammed_mem_pairCell D view ha
    obtain ⟨h', e⟩ := coupleProgrammed_mem_pairCell D view ha'
    rcases coupleProgrammed_pairOf_eq _ _ e with ⟨e1, -⟩ | ⟨e1, -⟩
    · exact e1
    · exact absurd (e1 ▸ h.1) h.2
  · refine List.Pairwise.imp (fun {j j'} hne => ?_) (List.nodup_finRange _)
    intro b hb hb'
    rw [List.mem_map] at hb hb'
    obtain ⟨⟨x, p⟩, hx, rfl⟩ := hb
    obtain ⟨⟨x', p'⟩, hx', e'⟩ := hb'
    obtain ⟨i, -, hi⟩ := List.mem_filterMap.1 hx
    obtain ⟨i', -, hi'⟩ := List.mem_filterMap.1 hx'
    obtain ⟨h, e⟩ := coupleProgrammed_mem_pairCell D view (b := p) (by rw [hi]; rfl)
    obtain ⟨h', e2⟩ := coupleProgrammed_mem_pairCell D view (b := p') (by rw [hi']; rfl)
    simp only at e'
    rcases coupleProgrammed_pairOf_eq _ _ (e.symm.trans (e'.symm ▸ e2)) with ⟨-, e3⟩ | ⟨e3, -⟩
    · exact hne e3
    · exact absurd (e3 ▸ h'.1) h.2

/-- After the draws of the dealer and of the high half of the parameter, each computation of
the stream world from the world of the tables after `programKeys` has the result and the
streams of the same computation before `programKeys`. -/
theorem coupleProgrammed_programKeys_fill {α : Type} (s : TableState C) (cache : HashSpec.QueryCache)
    (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α) :
    (($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun publicParam =>
      ($ᵗ (C.Term → BitVec 256) : ProbComp (C.Term → BitVec 256)) >>= fun seeds =>
      ($ᵗ (C.Pair → BitVec 256) : ProbComp (C.Pair → BitVec 256)) >>= fun pairs =>
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun high =>
        (fun r => (r.1, r.2.2)) <$> (simulateQ worldImpl oa).run
          (tableWorld cache (programKeys (byteWorld aes) D (Tsig.lanes2 publicParam)
            (coalitionKeys D (coupleProgrammedDealer publicParam seeds pairs)) (Tsig.lanes4 high) view s))) =ᵈ
      (fun r => (r.1, r.2.2)) <$> (simulateQ worldImpl oa).run (tableWorld cache s) := by
  simp only [coupleProgrammed_tableWorld_programKeys]
  let run := fun c : HashSpec.QueryCache =>
    (fun r => (r.1, r.2.2)) <$> (simulateQ worldImpl oa).run (c, s.streams)
  let c0 := (tableWorld cache s).1
  let x := coupleProgrammedParamCell D view
  let Wt := fun (seeds : C.Term → BitVec 256) (c : HashSpec.QueryCache) =>
    coupleProgrammedWrites (coupleProgrammedTermCells D view) (fun T => coupleProgrammedEnc (seeds T)) c
  let Wp := fun (pairs : C.Pair → BitVec 256) (c : HashSpec.QueryCache) =>
    coupleProgrammedWrites (coupleProgrammedPairCells D view) (fun p => coupleProgrammedEnc (pairs p)) c
  have hp := coupleProgrammedWrites_uniform coupleProgrammedEnc coupleProgrammedEnc_uniform oa
    (coupleProgrammedPairCells D view) (coupleProgrammedPairCells_nodup D view)
  have ht := coupleProgrammedWrites_uniform coupleProgrammedEnc coupleProgrammedEnc_uniform oa
    (coupleProgrammedTermCells D view) (coupleProgrammedTermCells_nodup D view)
  show (($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun publicParam =>
      ($ᵗ (C.Term → BitVec 256) : ProbComp (C.Term → BitVec 256)) >>= fun seeds =>
      ($ᵗ (C.Pair → BitVec 256) : ProbComp (C.Pair → BitVec 256)) >>= fun pairs =>
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun high =>
        run (Wp pairs (Wt seeds (coupleProgrammedWrite x (coupleProgrammedParamValue publicParam high) c0)))) =ᵈ
    run c0
  calc _ =ᵈ (($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun publicParam =>
        ($ᵗ (C.Term → BitVec 256) : ProbComp (C.Term → BitVec 256)) >>= fun seeds =>
        ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun high =>
        ($ᵗ (C.Pair → BitVec 256) : ProbComp (C.Pair → BitVec 256)) >>= fun pairs =>
          run (Wp pairs (Wt seeds (coupleProgrammedWrite x (coupleProgrammedParamValue publicParam high) c0)))) :=
        EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ =>
          OracleComp.EvalDistEq.bind_bind_swap _ _ _
    _ =ᵈ (($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun publicParam =>
        ($ᵗ (C.Term → BitVec 256) : ProbComp (C.Term → BitVec 256)) >>= fun seeds =>
        ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun high =>
          run (Wt seeds (coupleProgrammedWrite x (coupleProgrammedParamValue publicParam high) c0))) :=
        EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ =>
          EvalDistEq.bind_right _ fun _ => (hp _ _).symm
    _ =ᵈ (($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun publicParam =>
        ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun high =>
        ($ᵗ (C.Term → BitVec 256) : ProbComp (C.Term → BitVec 256)) >>= fun seeds =>
          run (Wt seeds (coupleProgrammedWrite x (coupleProgrammedParamValue publicParam high) c0))) :=
        EvalDistEq.bind_right _ fun _ => OracleComp.EvalDistEq.bind_bind_swap _ _ _
    _ =ᵈ (($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun publicParam =>
        ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun high =>
          run (coupleProgrammedWrite x (coupleProgrammedParamValue publicParam high) c0)) :=
        EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ => (ht _ _).symm
    _ =ᵈ ((($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun publicParam =>
        ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun high =>
          (pure (coupleProgrammedParamValue publicParam high) : ProbComp HashOutput)) >>= fun v =>
            run (coupleProgrammedWrite x v c0)) := by
        simp only [bind_assoc, pure_bind]
        exact EvalDistEq.rfl
    _ =ᵈ (($ᵗ HashOutput : ProbComp HashOutput) >>= fun v => run (coupleProgrammedWrite x v c0)) :=
        EvalDistEq.bind_left coupleProgrammedParamValue_uniform _
    _ =ᵈ run c0 := (coupleProgrammedWrite_presample oa x c0 s.streams).symm

end Dealt

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing
