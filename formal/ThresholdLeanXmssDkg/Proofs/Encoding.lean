module

public import ThresholdLeanXmssDkg.Proofs.ByteOracle
public import ThresholdLeanXmssDkg.BuildingBlocks
public import ThresholdLeanXmss.Proofs.Bytes.Bytes
public import Mathlib.Combinatorics.Colex

/-!
# Injectivity of setup hash encodings

Tags distinguish the hash domains. Within each domain the bytes determine the fields of the
query.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashInput)
open EthLib.Cryptography.Hash.Keccak (Lanes2 Lanes4 lanesBytes)

variable {C : Committee}

/-! ## The commitment has one reveal -/

/-- Splitting the byte string into fixed-width seed encodings recovers the list of seeds. -/
private theorem seedsBytes_injective : Function.Injective seedsBytes := by
  intro a
  induction a with
  | nil =>
      intro b h
      cases b with
      | nil => rfl
      | cons y b =>
          have := congrArg List.length h
          simp [seedsBytes] at this
          omega
  | cons x a ih =>
      intro b h
      cases b with
      | nil =>
          have := congrArg List.length h
          simp [seedsBytes] at this
      | cons y b =>
          simp only [seedsBytes, List.flatMap_cons] at h
          obtain ⟨hxy, hab⟩ := List.append_inj h (by simp)
          rw [Lanes4.bytes_injective (Vector.toList_inj.mp hxy), ih hab]

/-- A commit input fixes its reveal. -/
theorem commitBytes_injective (phase : Phase) (i j : C.Party) : Function.Injective
    (commitBytes phase i j) := by
  intro a b h
  simp only [commitBytes, List.append_assoc] at h
  exact seedsBytes_injective (List.append_cancel_left (List.append_cancel_left h))

/-- The operator byte identifies its operator when the index fits in one byte. -/
theorem partyByte_injective (hn : C.n ≤ 256) : Function.Injective (partyByte (C := C)) := by
  intro i j h
  have := congrArg UInt8.toNat h
  simp only [partyByte, UInt8.toNat_ofNat'] at this
  have hi := i.isLt
  have hj := j.isLt
  exact Fin.ext (by omega)

/-- When each operator index fits in one byte, a commitment input determines the phase, sender,
receiver and reveal. -/
private theorem commitBytes_inj (hn : C.n ≤ 256) {phase phase' : Phase} {i i' j j' : C.Party}
    {reveal reveal' : List Seed}
    (h : commitBytes phase i j reveal = commitBytes phase' i' j' reveal') :
    phase = phase' ∧ i = i' ∧ j = j' ∧ reveal = reveal' := by
  simp only [commitBytes, List.append_assoc] at h
  have h := List.append_cancel_left h
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
  obtain ⟨hp, hi, hj, hr⟩ := h
  refine ⟨?_, partyByte_injective hn hi, partyByte_injective hn hj, seedsBytes_injective hr⟩
  cases phase <;> cases phase' <;> first | rfl | exact absurd hp (by decide)

/-- The reveal of a commit input of `i` to `j` in a phase, or nothing for other bytes. -/
noncomputable def decodeCommit (phase : Phase) (i j : C.Party) (input : HashInput) : Option
    (List Seed) :=
  open Classical in if h : ∃ reveal, input = commitBytes phase i j reveal then some h.choose else
      none

/-- The decoding of a commit input gives its reveal. -/
theorem decodeCommit_commitBytes (phase : Phase) (i j : C.Party) (reveal : List Seed) :
    decodeCommit phase i j (commitBytes phase i j reveal) = some reveal := by
  unfold decodeCommit
  split
  · next h => exact congrArg some (commitBytes_injective phase i j h.choose_spec).symm
  · next h => exact absurd ⟨reveal, rfl⟩ h

/-- An input that is no commit input of `i` to `j` has no reveal.
A malformed input is one. -/
theorem decodeCommit_eq_none (phase : Phase) (i j : C.Party) (input : HashInput)
    (h : ∀ reveal, input ≠ commitBytes phase i j reveal) : decodeCommit phase i j input = none := by
  unfold decodeCommit
  split
  · next h' => exact absurd h'.choose_spec (h _)
  · rfl

/-! ## The mask of a quorum -/

/-- The quorum mask is below `2^n` because each of its set bits has an index below `n`. -/
private theorem quorumBits_lt (J : C.Quorum) : ∑ j ∈ J.1, 2 ^ j.val < 2 ^ C.n := by
  calc ∑ j ∈ J.1, 2 ^ j.val ≤ ∑ j : C.Party, 2 ^ j.val :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = ∑ k ∈ Finset.range C.n, 2 ^ k := (Fin.sum_univ_eq_sum_range (fun k => 2 ^ k) C.n)
    _ < 2 ^ C.n := by
        have := Nat.geomSum_eq (le_refl 2) C.n
        have hpos : 0 < 2 ^ C.n := by positivity
        omega

/-- Distinct quorums have distinct bit masks when each operator has a bit in the quorum
encoding. -/
theorem quorumBytes_injective (hn : C.n ≤ 32) : Function.Injective (Tsig.quorumBytes (C := C)) := by
  intro J J' h
  have hJ := lt_of_lt_of_le (quorumBits_lt J) (Nat.pow_le_pow_right (by decide) hn)
  have hJ' := lt_of_lt_of_le (quorumBits_lt J') (Nat.pow_le_pow_right (by decide) hn)
  simp only [Tsig.quorumBytes, List.range, List.range.loop, List.map_cons, List.map_nil,
      List.cons.injEq,
    and_true] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  have b0 := congrArg UInt8.toNat h0
  have b1 := congrArg UInt8.toNat h1
  have b2 := congrArg UInt8.toNat h2
  have b3 := congrArg UInt8.toNat h3
  simp only [UInt8.toNat_ofNat'] at b0 b1 b2 b3
  have hbits : ∑ j ∈ J.1, 2 ^ j.val = ∑ j ∈ J'.1, 2 ^ j.val := by
    norm_num at b0 b1 b2 b3 hJ hJ'
    omega
  have hmap : ∑ k ∈ J.1.map Fin.valEmbedding, 2 ^ k = ∑ k ∈ J'.1.map Fin.valEmbedding, 2 ^ k := by
    simpa [Finset.sum_map] using hbits
  exact Subtype.ext (Finset.map_injective _ (Finset.geomSum_injective (le_refl 2) hmap))

/-! ## Numbers in bytes -/

private theorem length_u64Bytes (x : ℕ) : (u64Bytes x).length = 8 := by simp [u64Bytes]

/-- Encoding a word emits one byte for each group of eight bits. -/
private theorem length_u32Bytes (x : ℕ) : (u32Bytes x).length = 4 := by simp [u32Bytes]

/-- Equal encoded machine words determine equal residues modulo the word range. -/
private theorem u64Bytes_inj {x y : ℕ} (h : u64Bytes x = u64Bytes y) : x % 2 ^ 64 = y % 2 ^ 64 := by
  simp only [u64Bytes, List.range, List.range.loop, List.map_cons, List.map_nil, List.cons.injEq,
    and_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have b0 := congrArg UInt8.toNat h0
  have b1 := congrArg UInt8.toNat h1
  have b2 := congrArg UInt8.toNat h2
  have b3 := congrArg UInt8.toNat h3
  have b4 := congrArg UInt8.toNat h4
  have b5 := congrArg UInt8.toNat h5
  have b6 := congrArg UInt8.toNat h6
  have b7 := congrArg UInt8.toNat h7
  simp only [UInt8.toNat_ofNat'] at b0 b1 b2 b3 b4 b5 b6 b7
  norm_num at b0 b1 b2 b3 b4 b5 b6 b7 ⊢
  omega

/-- Equal encoded length words determine equal residues modulo the length word range. -/
private theorem u32Bytes_inj {x y : ℕ} (h : u32Bytes x = u32Bytes y) : x % 2 ^ 32 = y % 2 ^ 32 := by
  simp only [u32Bytes, List.range, List.range.loop, List.map_cons, List.map_nil, List.cons.injEq,
    and_true] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  have b0 := congrArg UInt8.toNat h0
  have b1 := congrArg UInt8.toNat h1
  have b2 := congrArg UInt8.toNat h2
  have b3 := congrArg UInt8.toNat h3
  simp only [UInt8.toNat_ofNat'] at b0 b1 b2 b3
  norm_num at b0 b1 b2 b3 ⊢
  omega

/-- A flat map of blocks of one positive length is injective where each block is. -/
private theorem flatMap_inj_of_length {α β : Type} (f : α → List β) (m : ℕ) (hm : 0 < m)
    (hf : ∀ x, (f x).length = m) (P : α → Prop) (hinj : ∀ x y, P x → P y → f x = f y → x = y) :
    ∀ (L L' : List α), (∀ x ∈ L, P x) → (∀ x ∈ L', P x) → L.flatMap f = L'.flatMap f → L = L'
  | [], [], _, _, _ => rfl
  | [], y :: L', _, _, h => by
      have := congrArg List.length h
      simp [hf] at this
      omega
  | x :: L, [], _, _, h => by
      have := congrArg List.length h
      simp [hf] at this
      omega
  | x :: L, y :: L', hL, hL', h => by
      simp only [List.flatMap_cons] at h
      obtain ⟨hxy, hrest⟩ := List.append_inj h (by rw [hf, hf])
      rw [hinj x y (hL x (by simp)) (hL' y (by simp)) hxy,
        flatMap_inj_of_length f m hm hf P hinj L L' (fun z hz => hL z (by simp [hz]))
          (fun z hz => hL' z (by simp [hz])) hrest]

/-- The encoding uses one machine word per digit in the machine-word radix. -/
private theorem length_wideBytes (x : ℕ) : (wideBytes x).length = 8 * (Nat.digits (2 ^ 64) x).length := by
  simp only [wideBytes, List.length_flatMap, length_u64Bytes, List.map_const', List.sum_replicate,
      smul_eq_mul]
  ring

/-- The wide bytes of a number fix the number. -/
private theorem wideBytes_injective : Function.Injective wideBytes := by
  intro x y h
  have hlt : ∀ z, ∀ d ∈ Nat.digits (2 ^ 64) z, d < 2 ^ 64 := fun z d hd =>
    Nat.digits_lt_base (by norm_num) hd
  have := flatMap_inj_of_length u64Bytes 8 (by norm_num) length_u64Bytes (· < 2 ^ 64)
    (fun a b ha hb hab => by
      have := u64Bytes_inj hab
      rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this)
    _ _ (hlt x) (hlt y) h
  exact Nat.digits_inj_iff.mp this

/-- A number outside a single machine word requires at least two machine-word digits. -/
private theorem two_le_length_digits {x : ℕ} (hx : 2 ^ 64 ≤ x) : 2 ≤ (Nat.digits (2 ^ 64) x).length := by
  rw [Nat.digits_def' (by norm_num) (by omega),
    Nat.digits_def' (by norm_num) (Nat.div_pos hx (by norm_num))]
  simp

/-! ## Lists of bits in bytes -/

private theorem foldr_bits_lt (bits : List Bit) : bits.foldr (fun bit rest => bit.val + 2 * rest) 0 < 2 ^
    bits.length := by
  induction bits with
  | nil => simp
  | cons b bits ih =>
      have hb : b.val < 2 := ZMod.val_lt b
      simp only [List.foldr_cons, List.length_cons, pow_succ]
      omega

/-- Two bit lists of one length with the same binary value are equal. -/
private theorem foldr_bits_inj : ∀ {a b : List Bit}, a.length = b.length →
    a.foldr (fun bit rest => bit.val + 2 * rest) 0 = b.foldr
        (fun bit rest => bit.val + 2 * rest) 0 → a = b
  | [], [], _, _ => rfl
  | x :: a, y :: b, hlen, h => by
      have hx : x.val < 2 := ZMod.val_lt x
      have hy : y.val < 2 := ZMod.val_lt y
      simp only [List.foldr_cons] at h
      have hxy : x.val = y.val := by omega
      have hab : a = b := foldr_bits_inj (a := a) (b := b) (by simpa using hlen) (by omega)
      rw [ZMod.val_injective _ hxy, hab]

/-- A packed machine word determines a bit list of known length that fits in the word. -/
private theorem wordOfBits_inj {a b : List Bit} (hlen : a.length = b.length) (h64 : a.length ≤ 64)
    (h : wordOfBits a = wordOfBits b) : a = b := by
  have := congrArg UInt64.toNat h
  simp only [wordOfBits, UInt64.toNat_ofNat'] at this
  have ha := lt_of_lt_of_le (foldr_bits_lt a) (Nat.pow_le_pow_right (by norm_num) h64)
  have hb := lt_of_lt_of_le (foldr_bits_lt b) (Nat.pow_le_pow_right (by norm_num) (hlen ▸ h64))
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact foldr_bits_inj hlen this

/-- Rounding the number of bits up to whole machine words gives the packed word count. -/
private theorem length_packWords : ∀ (fuel : ℕ) (bits : List Bit), bits.length ≤ 64 * fuel →
    (packWords fuel bits).length = (bits.length + 63) / 64
  | 0, bits, h => by simp only [packWords, List.length_nil]; omega
  | _ + 1, [], _ => by simp [packWords]
  | fuel + 1, x :: bits, h => by
      rw [packWords, List.length_cons, length_packWords fuel ((x :: bits).drop 64)
          (by simp at h ⊢; omega)]
      simp only [List.length_drop, List.length_cons]
      omega

/-- Packing bit lists of one length that fit the fuel is injective. -/
private theorem packWords_inj : ∀ (fuel : ℕ) {a b : List Bit}, a.length = b.length → a.length ≤ 64 * fuel →
    packWords fuel a = packWords fuel b → a = b
  | 0, a, b, hlen, h, _ => by
      rw [List.eq_nil_of_length_eq_zero (by omega : a.length = 0),
        List.eq_nil_of_length_eq_zero (by omega : b.length = 0)]
  | _ + 1, [], [], _, _, _ => rfl
  | fuel + 1, x :: a, y :: b, hlen, h64, h => by
      simp only [packWords, List.cons.injEq] at h
      have htake := wordOfBits_inj (by simp at hlen ⊢; omega) (by simp) h.1
      have hdrop := packWords_inj fuel (by simp at hlen ⊢; omega) (by simp at h64 ⊢; omega) h.2
      rw [← List.take_append_drop 64 (x :: a), ← List.take_append_drop 64 (y :: b), htake, hdrop]

/-- The bit list encoding starts with the length word and appends the bytes of each packed word.
-/
private theorem length_bitsBytes (bits : List Bit) : (bitsBytes bits).length = 4 + 8 *
    ((bits.length + 63) / 64) := by
  simp only [bitsBytes, List.length_append, length_u32Bytes, List.length_flatMap, length_u64Bytes,
    List.map_const', List.sum_replicate, smul_eq_mul, packBits, length_packWords bits.length bits
        (by omega)]
  ring

/-- The packed word count and the residue in the length word recover the length and hence the
bit list. -/
private theorem bitsBytes_injective : Function.Injective bitsBytes := by
  intro a b h
  have hl := congrArg List.length h
  rw [length_bitsBytes, length_bitsBytes] at hl
  simp only [bitsBytes] at h
  obtain ⟨hlen32, hwords⟩ := List.append_inj h (by rw [length_u32Bytes, length_u32Bytes])
  have hmod := u32Bytes_inj hlen32
  have hlen : a.length = b.length := by omega
  have hw : packBits a = packBits b :=
    flatMap_inj_of_length (fun word : UInt64 => u64Bytes word.toNat) 8 (by norm_num)
      (fun _ => length_u64Bytes _) (fun _ => True)
      (fun x y _ _ hxy => by
        have := u64Bytes_inj hxy
        rw [Nat.mod_eq_of_lt x.toNat_lt, Nat.mod_eq_of_lt y.toNat_lt] at this
        exact UInt64.toNat_inj.mp this)
      _ _ (fun _ _ => trivial) (fun _ _ => trivial) hwords
  simp only [packBits, hlen] at hw
  exact packWords_inj _ hlen (by omega) hw

/-! ## The hash classes of the setup -/

private theorem byteArray_mk_inj {l l' : List UInt8} (h : (⟨l.toArray⟩ : ByteArray) = ⟨l'.toArray⟩) : l =
    l' := by
  have := congrArg (fun b : ByteArray => b.data.toList) h
  simpa using this

/-- A copy input fixes its values. -/
theorem copyInput_injective : Function.Injective copyInput := fun a b h => by
  unfold copyInput at h
  exact bitsBytes_injective (List.append_cancel_left (byteArray_mk_inj h))

/-- A history input fixes its values. -/
private theorem historyInput_injective : Function.Injective historyInput := fun a b h => by
  unfold historyInput at h
  exact bitsBytes_injective (List.append_cancel_left (byteArray_mk_inj h))

/-- A digest input fixes its salt and its history. -/
private theorem digestInput_inj {salt salt' : List Bit} {history history' : Seed}
    (h : digestInput salt history = digestInput salt' history') : salt = salt' ∧ history =
        history' := by
  unfold digestInput at h
  have h := List.append_cancel_left (by simpa only [List.append_assoc] using byteArray_mk_inj h)
  obtain ⟨hs, hh⟩ := List.append_inj' h (by simp)
  exact ⟨bitsBytes_injective hs, Lanes4.bytes_injective (Vector.toList_inj.mp hh)⟩

/-- A coin input fixes its tag, its label and its values, for all three of any size. -/
private theorem coinKeyInput_inj {a b a' b' : ℕ} {v v' : List Bit} (h : coinKeyInput a b v = coinKeyInput
    a' b' v') :
    a = a' ∧ b = b' ∧ v = v' := by
  have ht := Tsig.length_tag _ (by decide : "thlxmss-coin".toUTF8.size ≤ 32)
  unfold coinKeyInput at h
  split_ifs at h with hin hin'
  · have h := List.append_cancel_left (by simpa only [List.append_assoc] using byteArray_mk_inj h)
    obtain ⟨ha, h⟩ := List.append_inj h (by rw [length_u64Bytes, length_u64Bytes])
    obtain ⟨hb, hv⟩ := List.append_inj h (by rw [length_u64Bytes, length_u64Bytes])
    have ha := u64Bytes_inj ha
    have hb := u64Bytes_inj hb
    rw [Nat.mod_eq_of_lt hin.1, Nat.mod_eq_of_lt hin'.1] at ha
    rw [Nat.mod_eq_of_lt hin.2, Nat.mod_eq_of_lt hin'.2] at hb
    exact ⟨ha, hb, bitsBytes_injective hv⟩
  · exfalso
    have := congrArg List.length (byteArray_mk_inj h)
    simp only [List.length_append, ht, length_u64Bytes, length_bitsBytes, length_wideBytes] at this
    omega
  · exfalso
    have := congrArg List.length (byteArray_mk_inj h)
    simp only [List.length_append, ht, length_u64Bytes, length_bitsBytes, length_wideBytes] at this
    omega
  · have h := Encodable.encode_injective (wideBytes_injective (List.append_cancel_left
      (byteArray_mk_inj h)))
    simp only [Prod.mk.injEq] at h
    exact ⟨h.1, h.2.1, List.map_injective_iff.mpr (ZMod.val_injective 2) h.2.2⟩

/-- An expansion input fixes its key and its index, for an index of any size. -/
private theorem expandInput_inj {key key' : Seed} {k k' : ℕ} (h : expandInput key k = expandInput key' k') :
    key = key' ∧ k = k' := by
  unfold expandInput at h
  have h := List.append_cancel_left (by simpa only [List.append_assoc] using byteArray_mk_inj h)
  obtain ⟨hkey, hk⟩ := List.append_inj h (by simp)
  refine ⟨Lanes4.bytes_injective (Vector.toList_inj.mp hkey), ?_⟩
  split_ifs at hk with hin hin'
  · have := u64Bytes_inj hk
    rwa [Nat.mod_eq_of_lt hin, Nat.mod_eq_of_lt hin'] at this
  · exfalso
    have hl := congrArg List.length hk
    rw [length_u64Bytes, length_wideBytes] at hl
    have := two_le_length_digits (not_lt.mp hin')
    omega
  · exfalso
    have hl := congrArg List.length hk
    rw [length_u64Bytes, length_wideBytes] at hl
    have := two_le_length_digits (not_lt.mp hin)
    omega
  · exact wideBytes_injective hk

/-- A stream key input fixes its key. -/
theorem streamKeyInput_injective : Function.Injective streamKeyInput := fun a b h => by
  unfold streamKeyInput at h
  exact Lanes4.bytes_injective (Vector.toList_inj.mp (List.append_cancel_left (byteArray_mk_inj h)))

/-- The byte of a phase is injective. -/
private theorem phaseByte_injective : Function.Injective phaseByte := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- The byte of a key kind is injective. -/
private theorem kindByte_injective : Function.Injective kindByte := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- A derive input fixes its phase, its kind and its parts. -/
private theorem deriveBytes_inj {phase phase' : Phase} {kind kind' : KeyKind} {parts parts' : List Seed}
    (h : deriveBytes phase kind parts = deriveBytes phase' kind' parts') :
    phase = phase' ∧ kind = kind' ∧ parts = parts' := by
  simp only [deriveBytes, List.append_assoc] at h
  have h := List.append_cancel_left h
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
  exact ⟨phaseByte_injective h.1, kindByte_injective h.2.1, seedsBytes_injective h.2.2⟩

/-- A shared-keys input fixes its phase and its keys. -/
theorem sharedKeysBytes_inj {phase phase' : Phase} {keys keys' : List Seed}
    (h : sharedKeysBytes phase keys = sharedKeysBytes phase' keys') : phase = phase' ∧ keys =
        keys' := by
  simp only [sharedKeysBytes, List.append_assoc] at h
  have h := List.append_cancel_left h
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
  exact ⟨phaseByte_injective h.1, seedsBytes_injective h.2⟩

/-- A seed vote input fixes its public parameter. -/
private theorem voteSeedBytes_injective : Function.Injective voteSeedBytes := fun a b h => by
  simp only [voteSeedBytes, List.append_assoc] at h
  have h := List.append_cancel_left h
  simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
  exact Lanes2.bytes_injective (Vector.toList_inj.mp h)

/-- The fixed digest width determines the boundaries between successive encoded digests. -/
private theorem digestsBytes_injective : Function.Injective digestsBytes := fun a b h =>
  flatMap_inj_of_length (fun value : Digest => value.bytes.toList) 16 (by norm_num)
      (fun _ => by simp)
    (fun _ => True) (fun x y _ _ hxy => Lanes2.bytes_injective (Vector.toList_inj.mp hxy)) a b
    (fun _ _ => trivial) (fun _ _ => trivial) h

/-- A top vote input fixes its leaves and its root. -/
private theorem voteTopBytes_inj {leaves leaves' : Vector Digest (2 ^ LAYER_HEIGHT)} {root root' : Digest}
    (h : voteTopBytes leaves root = voteTopBytes leaves' root') : leaves = leaves' ∧ root =
        root' := by
  simp only [voteTopBytes, List.append_assoc] at h
  have h := List.append_cancel_left h
  simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
  obtain ⟨hl, hr⟩ := List.append_inj' h (by simp)
  exact ⟨Vector.toList_inj.mp (digestsBytes_injective hl), Lanes2.bytes_injective
      (Vector.toList_inj.mp hr)⟩

/-- A flat map of lists of length `m` has length `m` times the length of the list. -/
theorem length_flatMap_eq {α β : Type} (f : α → List β) (m : ℕ) (hf : ∀ x, (f x).length = m)
    (L : List α) :
    (L.flatMap f).length = m * L.length := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.flatMap_cons, List.length_append, hf, ih, List.length_cons]; ring

/-- Each digest contributes the bytes of its two lanes to the encoded list. -/
private theorem length_digestsBytes (values : List Digest) : (digestsBytes values).length = 16 *
    values.length :=
  length_flatMap_eq _ 16 (fun _ => by simp) values

/-- Each row encodes its three digests consecutively, so its width is three digest widths. -/
private theorem length_rowBytes (row : Digest × Digest × Digest) : (rowBytes row).length = 48 := by
  simp [rowBytes]

/-- The encoding of a row of three digests is injective. -/
private theorem rowBytes_injective : Function.Injective rowBytes := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  simp only [rowBytes, List.append_assoc] at h
  obtain ⟨ha, h⟩ := List.append_inj h (by simp)
  obtain ⟨hb, hc⟩ := List.append_inj h (by simp)
  simp only [Lanes2.bytes_injective (Vector.toList_inj.mp ha), Lanes2.bytes_injective
      (Vector.toList_inj.mp hb),
    Lanes2.bytes_injective (Vector.toList_inj.mp hc)]

/-- The bytes of the rows of `cpk`, in key order and then in chain order. -/
private theorem cpkBytes_injective :
    Function.Injective fun cpk : Vector (Vector (Digest × Digest × Digest) V) (2 ^ LAYER_HEIGHT) =>
      cpk.toList.flatMap fun rows => rows.toList.flatMap rowBytes := by
  have hblock : ∀ rows : Vector (Digest × Digest × Digest) V,
      (rows.toList.flatMap rowBytes).length = 48 * V :=
    fun rows => by rw [length_flatMap_eq _ 48 length_rowBytes, Vector.length_toList]
  intro cpk cpk' h
  refine Vector.toList_inj.mp (flatMap_inj_of_length _ (48 * V) (by decide) hblock (fun _ => True)
    (fun x y _ _ hxy => Vector.toList_inj.mp (flatMap_inj_of_length rowBytes 48
        (by norm_num) length_rowBytes
      (fun _ => True) (fun a b _ _ hab => rowBytes_injective hab) _ _ (fun _ _ => trivial)
      (fun _ _ => trivial) hxy)) _ _ (fun _ _ => trivial) (fun _ _ => trivial) h)

/-- A layer signature in bytes fixes the signature. -/
private theorem layerSignatureBytes_injective : Function.Injective layerSignatureBytes := by
  rintro ⟨r, cv, p⟩ ⟨r', cv', p'⟩ h
  simp only [layerSignatureBytes, List.append_assoc] at h
  obtain ⟨hr, h⟩ := List.append_inj h (by simp)
  obtain ⟨hcv, hp⟩ := List.append_inj h (by simp [length_digestsBytes])
  rw [Lanes2.bytes_injective (Vector.toList_inj.mp hr), Vector.toList_inj.mp
      (digestsBytes_injective hcv),
    Vector.toList_inj.mp (digestsBytes_injective hp)]

/-- A bottom vote input fixes its tree index and its tree. -/
private theorem voteBottomBytes_inj {b b' : Fin (2 ^ LAYER_HEIGHT)} {tree tree' : Tsig.BottomTree}
    (h : voteBottomBytes b tree = voteBottomBytes b' tree') : b = b' ∧ tree = tree' := by
  obtain ⟨cpk, commitments, root, signature⟩ := tree
  obtain ⟨cpk', commitments', root', signature'⟩ := tree'
  have hcpk : ∀ c : Vector (Vector (Digest × Digest × Digest) V) (2 ^ LAYER_HEIGHT),
      (c.toList.flatMap fun rows => rows.toList.flatMap rowBytes).length = 48 * V * 2 ^
          LAYER_HEIGHT := fun c => by
    rw [length_flatMap_eq _ (48 * V) (fun rows => by rw [length_flatMap_eq _ 48 length_rowBytes,
        Vector.length_toList]),
      Vector.length_toList]
  simp only [voteBottomBytes, List.append_assoc] at h
  have h := List.append_cancel_left h
  simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
  obtain ⟨hb, h⟩ := List.append_inj h (by rw [length_u32Bytes, length_u32Bytes])
  obtain ⟨hc, h⟩ := List.append_inj h (by rw [hcpk, hcpk])
  obtain ⟨hcom, h⟩ := List.append_inj h (by simp [length_digestsBytes])
  obtain ⟨hroot, hsig⟩ := List.append_inj h (by simp)
  have hb := u32Bytes_inj hb
  have hlt := b.isLt
  have hlt' := b'.isLt
  simp only [LAYER_HEIGHT] at hlt hlt'
  refine ⟨Fin.ext (by omega), ?_⟩
  rw [cpkBytes_injective hc, Vector.toList_inj.mp (digestsBytes_injective hcom),
    Lanes2.bytes_injective (Vector.toList_inj.mp hroot), layerSignatureBytes_injective hsig]

/-! ## All setup classes together -/

/-- The byte input of a typed setup input. -/
def setupBytes : SetupQuery C → List UInt8
  | .commit phase i j reveal => commitBytes phase i j reveal
  | .derive phase kind parts => deriveBytes phase kind parts
  | .sharedKeys phase keys => sharedKeysBytes phase keys
  | .copy values => (copyInput values).data.toList
  | .history values => (historyInput values).data.toList
  | .digest salt history => (digestInput salt history).data.toList
  | .streamKey key => (streamKeyInput key).data.toList
  | .coinKey tag label values => (coinKeyInput tag label values).data.toList
  | .expand key index => (expandInput key index).data.toList
  | .voteSeed publicParam => voteSeedBytes publicParam
  | .voteTop leaves root => voteTopBytes leaves root
  | .voteBottom b tree => voteBottomBytes b tree

/-- The name of the tag of a typed setup input. -/
def setupTagName : SetupQuery C → String
  | .commit .. => "thlxmss-commit"
  | .derive .. => "thlxmss-derive"
  | .sharedKeys .. => "thlxmss-shared-keys"
  | .copy .. => "thlxmss-copy"
  | .history .. => "thlxmss-history"
  | .digest .. => "thlxmss-digest"
  | .streamKey .. => "rss-prss"
  | .coinKey .. => "thlxmss-coin"
  | .expand .. => "thlxmss-expand"
  | .voteSeed .. | .voteTop .. | .voteBottom .. => "thlxmss-vote"

/-- The input of a setup query starts with the tag of its name. -/
theorem setupBytes_tag (q : SetupQuery C) : ∃ rest, setupBytes q = Tsig.tag
    (setupTagName q) ++ rest := by
  cases q with
  | coinKey tag label values =>
      simp only [setupBytes, coinKeyInput]
      split_ifs <;> exact ⟨_, by simp [setupTagName, List.append_assoc]; rfl⟩
  | _ =>
      exact ⟨_, by
        simp [setupBytes, setupTagName, commitBytes, deriveBytes, sharedKeysBytes, copyInput,
          historyInput, digestInput, streamKeyInput, expandInput, voteSeedBytes, voteTopBytes,
          voteBottomBytes, List.append_assoc]
        rfl⟩

/-- Two byte arrays with the same list of bytes are equal. -/
private theorem byteArray_ext_toList {a b : ByteArray} (h : a.data.toList = b.data.toList) : a = b := by
  cases a
  cases b
  congr
  exact Array.toList_inj.mp h

/-- When operator indices fit in one byte, the encoding determines each typed setup query.
Distinct queries therefore use distinct byte oracle inputs. -/
theorem setupBytes_injective (hn : C.n ≤ 256) : Function.Injective (setupBytes (C := C)) := by
  intro q q' h
  obtain ⟨rest, hq⟩ := setupBytes_tag q
  obtain ⟨rest', hq'⟩ := setupBytes_tag q'
  have hsize : ∀ q : SetupQuery C, (Tsig.tag (setupTagName q)).length = 32 := fun q =>
    Tsig.length_tag _ (by cases q <;> simp only [setupTagName] <;> decide)
  have htag := (List.append_inj (hq ▸ hq' ▸ h) (by rw [hsize, hsize])).1
  cases q <;> cases q' <;> simp only [setupTagName] at htag <;> simp only [setupBytes] at h
  all_goals first
    | exact absurd htag (by decide +kernel)
    | (obtain ⟨h1, h2, h3, h4⟩ := commitBytes_inj hn h; subst h1 h2 h3 h4; rfl)
    | (obtain ⟨h1, h2, h3⟩ := deriveBytes_inj h; subst h1 h2 h3; rfl)
    | (obtain ⟨h1, h2⟩ := sharedKeysBytes_inj h; subst h1 h2; rfl)
    | (rw [copyInput_injective (byteArray_ext_toList h)])
    | (rw [historyInput_injective (byteArray_ext_toList h)])
    | (obtain ⟨h1, h2⟩ := digestInput_inj (byteArray_ext_toList h); subst h1 h2; rfl)
    | (rw [streamKeyInput_injective (byteArray_ext_toList h)])
    | (obtain ⟨h1, h2, h3⟩ := coinKeyInput_inj (byteArray_ext_toList h); subst h1 h2 h3; rfl)
    | (obtain ⟨h1, h2⟩ := expandInput_inj (byteArray_ext_toList h); subst h1 h2; rfl)
    | (rw [voteSeedBytes_injective h])
    | (obtain ⟨h1, h2⟩ := voteTopBytes_inj h; subst h1 h2; rfl)
    | (obtain ⟨h1, h2⟩ := voteBottomBytes_inj h; subst h1 h2; rfl)
    | (simp [voteSeedBytes, voteTopBytes, voteBottomBytes] at h)

/-! ## The bits of a digest -/

/-- The low `n` bits of a number, summed with their weights, are the number modulo `2 ^ n`. -/
private theorem sum_testBit_mul_two_pow (x n : ℕ) :
    ∑ k ∈ Finset.range n, (if x.testBit k then 1 else 0) * 2 ^ k = x % 2 ^ n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ n) with h | h <;> simp [h, mul_comm]

/-- The value of the bit of a Boolean is 1 for `true` and 0 for `false`. -/
private theorem val_bit (b : Bool) : ((if b then 1 else 0 : Bit)).val = if b then 1 else 0 := by
  cases b <;> rfl

/-- `digestOfBits` inverts `bitsOfDigest`. -/
theorem digestOfBits_bitsOfDigest (d : Digest) : digestOfBits (bitsOfDigest d) = d := by
  have hlo : ∀ k ∈ Finset.range 64, ((bitsOfDigest d).getD k 0).val * 2 ^ k =
      (if d.lo.toNat.testBit k then 1 else 0) * 2 ^ k := by
    intro k hk
    have hk : k < 64 := Finset.mem_range.mp hk
    rw [bitsOfDigest, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp only [show k < 128 by omega, ↓reduceDIte, Option.getD_some, hk, ↓reduceIte, val_bit,
        BitVec.getLsbD, UInt64.toNat_toBitVec]
  have hhi : ∀ k ∈ Finset.range 64, ((bitsOfDigest d).getD (64 + k) 0).val * 2 ^ k =
      (if d.hi.toNat.testBit k then 1 else 0) * 2 ^ k := by
    intro k hk
    have hk : k < 64 := Finset.mem_range.mp hk
    rw [bitsOfDigest, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp only [show 64 + k < 128 by omega, ↓reduceDIte, Option.getD_some, show ¬ 64 + k < 64 by
        omega, ↓reduceIte, Nat.add_sub_cancel_left, val_bit, BitVec.getLsbD,
      UInt64.toNat_toBitVec]
  simp only [digestOfBits, Finset.sum_congr rfl hlo, Finset.sum_congr rfl hhi,
      sum_testBit_mul_two_pow]
  cases d with
  | mk lo hi =>
      congr 1 <;> apply UInt64.toNat_inj.mp <;>
        simp [Nat.mod_eq_of_lt (UInt64.toNat_lt _)]

/-! ## An input of the MPC is no setup input -/

/-- Each setup tag has an underscore at the domain byte because its name ends before the padding
at that offset. -/
theorem setupTags_byte (block : List UInt8) (h : block ∈ setupTags) : block[24]? = some 95 := by
  simp only [setupTags, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- Three eight-byte lanes precede the fourth, so its low byte has offset 24. -/
theorem lanesBytes_byte (a b c d : UInt64) (rest : List UInt64) :
    (lanesBytes ⟨a :: b :: c :: d :: rest⟩)[24]? = some d.toUInt8 := by
  simp only [lanesBytes, List.flatMap_cons, Hash.Keccak.Internal.bytesOfLane, List.cons_append]
  rfl

end ThresholdLeanXmss.Dkg
