module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.Statements
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.CostCore
public import EthLib.Cryptography.Proofs.Xmss.Cost

/-!
# The reduction contract: `DealerCost`, `ReplyCost` and `CheckCost`

The hash calls of `hashRom C` are charged their padded Keccak blocks. A call of `H` on `k` lanes is
charged `hashBlocks k`. The PRF input of 80 bytes and the mask input of 116 bytes are one block
each. The counts of `CostCore.lean` give the three statements, with `M = termCount C`, `L = 2^16`
and `Z = 2^32`.

| Part | Proved count | Bound |
| --- | --- | --- |
| The dealer | `L (58 M + 183)` | `dealerBlocks C` |
| An answer to `tree` | `L (175 M + 193) + 60 M + Z + 268` | `replyBlocks C` |
| An answer to `round1` | `M + n` | `replyBlocks C` |
| An answer to `round2` | `L (175 M + 193) + 118 M + 59 n + 2 Z + 270` | `replyBlocks C` |
| The whole check | `L (175 M + 202) + 118 M + 2 Z + 629` | `replyBlocks C` |
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction

open OracleComp OracleSpec
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec blockCost)
open EthLib.Cryptography.SufCma (hashCharge)
open EthLib.Cryptography.Hash.Keccak (hashBlocks digestEquiv)
open EthLib.Base (listEquivByteArray)
open PFunctor.FreeM (IsChargeBound isChargeBound_pure isChargeBound_map_iff')
open ThresholdLeanXmss.Tprf
open Tsig (Point)

namespace Cost

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee}

theorem toList_loop_length (bs : ByteArray) (i : ℕ) (r : List UInt8) :
    (ByteArray.toList.loop bs i r).length = r.length + (bs.size - i) := by
  fun_induction ByteArray.toList.loop bs i r with
  | case1 i r h ih => rw [ih, List.length_cons]; omega
  | case2 i r h => rw [List.length_reverse]; omega

/-- A tag is 32 bytes when its name has at most 32 bytes. -/
theorem tag_length (name : String) (h : name.toUTF8.size ≤ 32) : (Tsig.tag name).length = 32 := by
  simp only [Tsig.tag, List.length_append, List.length_replicate, ByteArray.toList, toList_loop_length,
    List.length_nil]
  omega

theorem prfInput_size (seed : Seed) (x : Point) : (Tsig.prfInput seed x).size = 80 := by
  simp only [Tsig.prfInput, ByteArray.size, List.size_toArray, List.length_append, Vector.length_toList,
    tag_length "thlxmss-prf" (by decide)]

theorem maskInput_size (key : Seed) (x : Point) (message : Message) (J : C.Quorum) :
    (Tsig.maskInput key x message J).size = 116 := by
  simp only [Tsig.maskInput, ByteArray.size, List.size_toArray, List.length_append, Vector.length_toList,
    tag_length "thlxmss-mask" (by decide), Tsig.quorumBytes, List.length_map, List.length_range]

/-- One query on at most 135 bytes is one block. -/
theorem bytes_cost (input : ByteArray) (h : input.size < 136) :
    IsChargeBound (digestEquiv <$> liftM (HashSpec.query (listEquivByteArray.symm input)) :
      OracleComp (unifSpec + HashSpec) _) (hashCharge (hs := HashSpec) blockCost) 1 := by
  refine (isChargeBound_map_iff' _ _).2 ?_
  have hcost : blockCost (listEquivByteArray.symm input) ≤ 1 := by
    simp only [blockCost, Equiv.apply_symm_apply, Hash.Keccak.keccak256Cost, Hash.Keccak.blockCount,
      Hash.Keccak.RATE_256]
    omega
  exact ⟨(zero_add _).trans_le hcost, fun _ => (zero_add _).trans_le hcost⟩

theorem hashRom_lanes (x : Array UInt64) :
    IsChargeBound ((hashRom C).lanes x) (hashCharge (hs := HashSpec) blockCost) (hashBlocks x.size) :=
  HashSig.isChargeBound_queryLanes x

theorem hashRom_prf (seed : Seed) (x : Point) :
    IsChargeBound ((hashRom C).prf seed x) (hashCharge (hs := HashSpec) blockCost) 1 :=
  (isChargeBound_map_iff' _ _).2 (bytes_cost _ (by rw [prfInput_size]; omega))

theorem hashRom_mask (key : Seed) (x : Point) (message : Message) (J : C.Quorum) :
    IsChargeBound ((hashRom C).mask key x message J) (hashCharge (hs := HashSpec) blockCost) 1 :=
  (isChargeBound_map_iff' _ _).2 (bytes_cost _ (by rw [maskInput_size]; omega))

theorem terms_length : C.terms.length = termCount C := by
  simp [Committee.terms, termCount, Fintype.card_finset_len]

theorem trials_eq : MAX_RANDOMIZER_TRIALS = 2 ^ 32 := by
  unfold MAX_RANDOMIZER_TRIALS
  rfl

theorem bottomOnce_rom (st : Tsig.SignerState C) (b : Fin (2 ^ LAYER_HEIGHT)) :
    IsChargeBound (Tsig.bottomOnce (hashRom C) st b) (hashCharge (hs := HashSpec) blockCost)
      (2 ^ LAYER_HEIGHT * (175 * termCount C + 193) + 59 * termCount C + 2 ^ 32 + 268) := by
  rw [← terms_length, ← trials_eq]
  exact bottomOnce_cost hashRom_lanes hashRom_prf st b

theorem eval_rom (keys : Tsig.Keys C) (i : C.Party) (J : C.Quorum) (x : Point) (message : Message) :
    IsChargeBound (Tsig.eval (hashRom C) keys i J x message) (hashCharge (hs := HashSpec) blockCost)
      (termCount C + C.n) := by
  rw [← terms_length]
  exact eval_cost hashRom_prf hashRom_mask keys i J x message

end Cost

open Cost

/-- The dealer costs at most `dealerBlocks C` blocks, for at most 32 operators. -/
theorem dealerCost (C : Committee) : DealerCost C := by
  intro _
  have htop := topTree_cost hashRom_lanes hashRom_prf (C := C)
  rw [terms_length] at htop
  refine (((SufCma.isChargeBound_hashCharge_liftM blockCost _).bind fun _ =>
    (SufCma.isChargeBound_hashCharge_liftM blockCost _).bind fun _ =>
      (SufCma.isChargeBound_hashCharge_liftM blockCost _).bind fun _ =>
        (htop _ _).bind fun _ => isChargeBound_pure (B := 0) _).bind fun _ =>
          isChargeBound_pure (B := 0) _).mono (le_of_eq ?_)
  simp only [dealerBlocks, Nat.zero_add, Nat.add_zero]

/-- Each answer of the operators costs at most `replyBlocks C` blocks, for at most 32 operators. -/
theorem replyCost (C : Committee) : ReplyCost C := by
  intro hn st request
  have hL : 1 ≤ 2 ^ LAYER_HEIGHT := Nat.one_le_two_pow
  cases request with
  | corrupt i =>
      change IsChargeBound (Tsig.answer (hashRom C) st (.corrupt i)) _ _
      simp only [Tsig.answer]
      split <;> exact isChargeBound_pure _
  | tree b =>
      refine ((bottomOnce_rom st b).bind (B₂ := termCount C) fun x => ?_).mono ?_
      · rcases x with ⟨_ | tree, st⟩
        · exact isChargeBound_pure _
        · refine (((F_cost hashRom_prf _ _).mono (le_of_eq terms_length)).bind fun _ =>
            isChargeBound_pure (B := 0) _).mono le_rfl
      · simp only [replyBlocks]
        ring_nf
        omega
  | round1 i J leafIndex message =>
      change IsChargeBound (Tsig.answer (hashRom C) st (.round1 i J leafIndex message)) _ _
      simp only [Tsig.answer]
      split
      · exact isChargeBound_pure _
      · refine ((eval_rom _ _ _ _ _).bind fun _ => isChargeBound_pure (B := 0) _).mono ?_
        simp only [replyBlocks, Nat.add_zero]
        ring_nf
        omega
  | round2 i J leafIndex message parts =>
      change IsChargeBound (Tsig.answer (hashRom C) st (.round2 i J leafIndex message parts)) _ _
      simp only [Tsig.answer]
      split
      · exact isChargeBound_pure _
      · refine ((bottomOnce_rom _ _).bind (B₂ := termCount C + C.n + (2 ^ 32 + 2 + 58 * (termCount C + C.n)))
          fun x => ?_).mono ?_
        · rcases x with ⟨_ | tree, st⟩
          · exact isChargeBound_pure _
          · refine (eval_rom _ _ _ _ _).bind fun _ => ((signRound2_cost hashRom_lanes hashRom_prf hashRom_mask
              _ _ _ _ _ _ _).bind fun _ => isChargeBound_pure (B := 0) _).mono ?_
            rw [terms_length, trials_eq, Nat.add_zero]
        · simp only [replyBlocks]
          ring_nf
          omega

/-- The whole check, with the build of the canonical signature, costs at most `replyBlocks C`
blocks, for at most 32 operators. -/
theorem checkCost (C : Committee) : CheckCost C := by
  intro _ out st y
  have hL : 1 ≤ 2 ^ LAYER_HEIGHT := Nat.one_le_two_pow
  have hhonest := honestSignature_cost hashRom_lanes hashRom_prf (C := C) st.dealer y.1.signature.leafIndex
    y.1.message
  rw [terms_length, trials_eq] at hhonest
  unfold Tsig.checkForgery
  refine ((EthLib.Cryptography.Xmss.Cost.isChargeBound_verifyWith_hashBlocks hashRom_lanes _ _ _).bind
    (B₂ := 2 ^ LAYER_HEIGHT * (175 * termCount C + 202) + 118 * termCount C + 2 * 2 ^ 32 + 443) fun _ => ?_).mono ?_
  · dsimp only
    split
    · exact ((isChargeBound_pure (B := 0) _).bind fun _ => isChargeBound_pure (B := 0) _).mono (Nat.zero_le _)
    · exact (hhonest.bind fun _ => (isChargeBound_pure (B := 0) _).bind fun _ =>
        isChargeBound_pure (B := 0) _).mono le_rfl
  · simp only [replyBlocks]
    ring_nf
    omega

end ThresholdLeanXmss.Reduction
