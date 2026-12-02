module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.Composition
public import ThresholdLeanXmss.Proofs.Bytes.Refinement
public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.HopFacts

/-!
# Facts of the two programs

- `F_valueSeeds` shows that `F` of the distinguisher is one query `value`.
- `commitment_eq` shows that the reduction hashes the commitment of the scheme.
- `signCodeword_genuine` shows that the search of round 2 is the search of `find`.
- `not_tagged_of_lane3` shows that a hash call of the scheme on lanes has no tag.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction

open OracleComp OracleSpec
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open LeanXmssStaged (PublicKeyA StateA)
open ThresholdLeanXmss.Tprf
open Tsig (Point Hash)

variable {C : Committee}

/-- A list of zero digests adds nothing. -/
theorem foldl_xor_zero (l : List Digest) (h : ∀ d ∈ l, d = ⟨0, 0⟩) (a : Digest) : l.foldl Tsig.xor a = a := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
      rw [List.foldl_cons, h b List.mem_cons_self, ih (fun d hd => h d (List.mem_cons_of_mem _ hd))]
      cases a
      simp [Tsig.xor]

/-- A term list with no marked term gives only zero digests. -/
theorem mapM_zero {m : Type → Type} [Monad m] [LawfulMonad m] (f : C.Term → m Digest) (l : List C.Term)
    (h : ∀ T ∈ l, f T = pure ⟨0, 0⟩) : l.mapM f = pure (l.map fun _ => ⟨0, 0⟩) := by
  induction l with
  | nil => simp
  | cons T l ih =>
      rw [List.mapM_cons, h T List.mem_cons_self, ih fun T' hT' => h T' (List.mem_cons_of_mem _ hT')]
      simp

/-- `F` of the distinguisher is one query `value`. With the seeds `valueSeeds C` and a PRF that
is `value` at the mark and zero at each other seed, `F` is `value`. -/
theorem F_valueSeeds {m : Type → Type} [Monad m] [LawfulMonad m] (hash : Hash C m) (value : Point → m Digest)
    (hprf : ∀ seed x, hash.prf seed x = if seed = ⟨1, 0, 0, 0⟩ then value x else pure ⟨0, 0⟩) (x : Point) :
    Tsig.F hash (valueSeeds C) x = value x := by
  have hnodup : C.terms.Nodup := Finset.nodup_toList _
  unfold Tsig.F
  cases hterms : C.terms with
  | nil =>
      -- The terms are not empty, because `t - 1 ≤ n`.
      exfalso
      have hcard : C.t - 1 ≤ (Finset.univ : Finset C.Party).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        unfold Committee.n
        omega
      obtain ⟨T, hT⟩ := Finset.exists_subset_card_eq hcard
      have hmem : (⟨T, hT.2⟩ : C.Term) ∈ C.terms := by simp [Committee.terms]
      rw [hterms] at hmem
      exact absurd hmem List.not_mem_nil
  | cons T rest =>
      rw [hterms] at hnodup
      have hfirst : hash.prf (valueSeeds C T) x = value x := by
        rw [hprf]
        simp [valueSeeds, hterms]
      have hrest : ∀ T' ∈ rest, hash.prf (valueSeeds C T') x = pure ⟨0, 0⟩ := by
        intro T' hT'
        have hne : T ≠ T' := fun h => (List.nodup_cons.1 hnodup).1 (h ▸ hT')
        rw [hprf]
        simp [valueSeeds, hterms, hne]
      rw [List.mapM_cons, hfirst, mapM_zero _ rest hrest]
      have hzero : ∀ a : Digest, (rest.map fun _ => (⟨0, 0⟩ : Digest)).foldl Tsig.xor a = a :=
        foldl_xor_zero _ (by simp)
      simp only [bind_assoc, pure_bind, List.foldl_cons, digest_zero_xor, hzero, bind_pure]

/-- `F` of `D` is the query `value` of the threshold-PRF experiment. -/
theorem F_hashD (x : Point) : Tsig.F (hashD C) (valueSeeds C) x = askB (.value x) :=
  F_valueSeeds (hashD C) (fun x => askB (.value x)) (fun _ _ => rfl) x

/-- The reduction hashes the commitment of the scheme. The commitment of `Tsig.signCodeword`
is the commitment of the staged signer, over each hash. -/
theorem commitment_eq {m : Type → Type} [Monad m] (hash : Hash C m) (publicParam : PublicParam) (e : UInt32)
    (seed : Digest) :
    Tsig.commitment hash publicParam e seed = LeanXmssStaged.commitment hash.lanes publicParam e seed :=
  rfl

/-- The reduction compares with the commitment of the leaf index in the staged public key. -/
theorem commitments_keyOf (pk : PublicKeyA) (leafIndex : LeafIndex) :
    (Vector.ofFn fun k : Fin (2 ^ LAYER_HEIGHT) =>
        pk.commitments[(Tsig.bottomKey (Tsig.treeOf leafIndex) k).toNat]?.getD ⟨0, 0⟩)[Tsig.keyOf leafIndex] =
      pk.commitments[leafIndex.toNat]?.getD ⟨0, 0⟩ := by
  simp [Tsig.bottomKey_treeOf_keyOf]

/-- The search of round 2 is the search of `find`. With the seed of the staged key as the
combined seed, `Tsig.signCodeword` is the commitment check and then `LeanXmssStaged.search`. -/
theorem signCodeword_genuine {m : Type → Type} [Monad m] [LawfulMonad m] (hash : Hash C m) (st : StateA)
    (c : Digest) (leafIndex : LeafIndex) (message : Message) :
    Tsig.signCodeword hash st.key.publicParam c leafIndex message (st.key.seed .bottom leafIndex) =
      Tsig.commitment hash st.key.publicParam leafIndex (st.key.seed .bottom leafIndex) >>= fun c' =>
        if c' ≠ c then pure none else LeanXmssStaged.search hash.lanes st leafIndex message := by
  simp only [Tsig.signCodeword, LeanXmssStaged.search, randomizerBase, LeanXmssStaged.IdealKey.prf, bind_pure_comp, bind_map_left]

/-- A hash call on lanes with a zero lane 3 has no tag. Each hash call of the scheme on lanes
is such a call, so the threshold-PRF experiment counts no own hash call of `D A`. -/
theorem not_tagged_of_lane3 (lanes : Array UInt64) (h : lanes[3]? = some 0) :
    ¬Tagged (Hash.Keccak.lanesBytes lanes) := by
  have hprf : "thlxmss-prf" ∈ Tsig.rustTagNames := by simp [Tsig.rustTagNames]
  have hmask : "thlxmss-mask" ∈ Tsig.rustTagNames := by simp [Tsig.rustTagNames]
  obtain ⟨-, -, hblocks⟩ := Tsig.rustTagNames_blocks
  rintro (htag | htag)
  · obtain ⟨h32, h0, -⟩ := hblocks _ hprf
    exact Tsig.tagged_ne_of_lane3 _ h32 h0 ((Hash.Keccak.lanesBytes lanes).drop 32) lanes h
      (by rw [← htag, List.take_append_drop])
  · obtain ⟨h32, h0, -⟩ := hblocks _ hmask
    exact Tsig.tagged_ne_of_lane3 _ h32 h0 ((Hash.Keccak.lanesBytes lanes).drop 32) lanes h
      (by rw [← htag, List.take_append_drop])

/-- An input `P ‖ A ‖ M` of `Th` has no tag. -/
theorem not_tagged_thInput (publicParam : PublicParam) (address : Address) (payload : Array UInt64) :
    ¬Tagged (Hash.Keccak.lanesBytes (thInput publicParam address payload)) :=
  not_tagged_of_lane3 _ (by
    rw [thInput, Array.getElem?_append_left (by simp)]
    rfl)

end ThresholdLeanXmss.Reduction
