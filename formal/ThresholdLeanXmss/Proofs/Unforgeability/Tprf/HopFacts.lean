module

public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.Hops
public import EthLib.Cryptography.Proofs.Hash.Keccak.Lanes

/-!
# The simulation claim: the facts of hop 3 and hop 5

- `not_exposed_empty`: no point is exposed at the start.
- `lowHalf_programmed`: a programmed hash answer has the wanted digest (hop 5).
- `fiberSum`: the slots of `fiberSlots` sum to `f` at each point (hop 3), with the sum laws of digests.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Tprf

open EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.HashSig (HashOutput)
open EthLib.Cryptography.Hash.Keccak (Lanes2 digestEquiv DIGEST_LEN_256)
open Tsig (Point)

variable {C : Committee}

/-- No point is exposed at the start. -/
theorem not_exposed_empty (x : Point) : ¬(Log.empty : Log C).Exposed x := by
  rintro ⟨ec, h⟩
  have := C.one_le_t
  simp [Log.empty] at h
  omega

/-! ## The programmed answer -/

/-- The first 16 bytes of a programmed hash answer are the bytes of the wanted value. -/
theorem programmed_bytes (value : Digest) (rest : HashOutput) (j : ℕ) (hj : j < 16) :
    (digestEquiv (programmed value rest))[j]'(Nat.lt_trans hj (by decide)) = value.bytes[j] := by
  simp only [programmed, Equiv.apply_symm_apply]
  exact (Vector.getElem_ofFn ..).trans (by simp only [hj, ↓reduceDIte])

/-- A programmed hash answer has the wanted value as the digest that `F` and `Eval'` read. -/
theorem programmed_digest (value : Digest) (rest : HashOutput) :
    Lanes2.read ⟨(digestEquiv (programmed value rest)).toArray⟩ 0 = value := by
  apply Lanes2.bytes_injective
  have hsize : 0 + 16 ≤ (⟨(digestEquiv (programmed value rest)).toArray⟩ : ByteArray).size := by
    simp [ByteArray.size, DIGEST_LEN_256]
  rw [Lanes2.bytes_read _ 0 hsize]
  apply Vector.ext
  intro j hj
  simp only [EthLib.Base.readBytes_eq_ofFn_data, Vector.getElem_ofFn, Nat.zero_add]
  exact programmed_bytes value rest j hj

/-- The lemma of hop 5 on the digest of a programmed answer. -/
theorem lowHalf_programmed : LowHalfProgrammed := programmed_digest

/-! ## The table with `F = f` -/

/-- The sum of digests is associative. -/
theorem digest_xor_assoc (a b c : Digest) : Tsig.xor (Tsig.xor a b) c = Tsig.xor a (Tsig.xor b c) := by
  simp [Tsig.xor, UInt64.xor_assoc]

/-- A digest that is added two times cancels. -/
theorem digest_xor_cancel (a b : Digest) : Tsig.xor (Tsig.xor a b) b = a := by
  cases a
  simp [Tsig.xor]

/-- The zero digest changes no sum. -/
theorem digest_zero_xor (a : Digest) : Tsig.xor ⟨0, 0⟩ a = a := by
  cases a
  simp [Tsig.xor]

/-- A sum from a start value is the start value and the sum from zero. -/
theorem foldl_xor (l : List Digest) (a : Digest) :
    l.foldl Tsig.xor a = Tsig.xor a (l.foldl Tsig.xor ⟨0, 0⟩) := by
  induction l generalizing a with
  | nil => cases a; simp [Tsig.xor]
  | cons b l ih => rw [List.foldl_cons, List.foldl_cons, ih, ih (Tsig.xor ⟨0, 0⟩ b), digest_zero_xor, digest_xor_assoc]

/-- The slots of `fiberSlots` sum to `f` at each point. Hop 3 uses this lemma. -/
theorem fiberSum : FiberSum C := by
  intro f u x
  obtain ⟨T, -⟩ := exists_term_superset (C := C) ∅ (Nat.zero_le _)
  have hne : C.terms ≠ [] := List.ne_nil_of_mem (Finset.mem_toList.mpr (Finset.mem_univ T))
  have hnodup : C.terms.Nodup := Finset.nodup_toList _
  unfold termSum fiberSlots
  revert hne hnodup
  generalize C.terms = terms
  intro hne hnodup
  cases terms with
  | nil => exact absurd rfl hne
  | cons T₀ rest =>
    have hT₀ : T₀ ∉ rest := (List.nodup_cons.mp hnodup).1
    have hfilter : (T₀ :: rest).filter (· ≠ T₀) = rest := by
      rw [List.filter_cons_of_neg (by simp), List.filter_eq_self]
      intro T hT
      exact decide_eq_true fun h => hT₀ (h ▸ hT)
    have hrest : ∀ T ∈ rest, T₀ ≠ T := fun T hT h => hT₀ (h ▸ hT)
    simp only [List.map_cons, List.foldl_cons, List.head?_cons, Option.some.injEq, ↓reduceIte, hfilter]
    have hmap : (rest.map fun T => lowHalf (if T₀ = T then
        programmed (List.foldl Tsig.xor (f x) (List.map (fun T => lowHalf (u (T, x)))
          (List.filter (fun T' => decide (T' ≠ T)) (T₀ :: rest)))) (u (T, x)) else u (T, x))) =
        rest.map fun T => lowHalf (u (T, x)) :=
      List.map_congr_left fun T hT => by simp only [hrest T hT, ↓reduceIte]
    rw [hmap, lowHalf_programmed, digest_zero_xor, foldl_xor _ (f x), foldl_xor _ (Tsig.xor _ _), digest_xor_cancel]

end ThresholdLeanXmss.Tprf
