module

public import ThresholdLeanXmssDkg.Proofs.OracleSimulation
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.MapMonad

/-!
# Stream and setup queries on the byte oracle

Each primitive reads its tagged byte input. Tag bytes distinguish PRF, mask and setup calls from
the fixed MPC inputs.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.SufCma (runIn)
open OracleComp OracleSpec ENNReal
open ThresholdLeanXmss.Reduction.MapMonad (mapHash)

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-! ## The oracles -/

open EthLib.Cryptography.HashSig (HashOutput) in
open EthLib.Cryptography.Hash.Keccak (digestEquiv lanes4BytesEquiv) in
/-- The four lanes of a seed hold the bits of a byte oracle answer. -/
def seedEquiv : HashOutput ≃ Seed := digestEquiv.trans lanes4BytesEquiv.symm

/-- The byte oracle's finite answers enumerate the scheme seeds through their lane encoding. -/
instance : Fintype Seed := Fintype.ofEquiv _ seedEquiv

/-- The hash call of `real` at a setup input that gives a seed.
A stream key gives no seed, since its stream gives bits. -/
def setupCall {m : Type → Type} (real : Hash C m) : SetupQuery C → Option (m Seed)
  | .commit phase i j reveal => some (real.commit phase i j reveal)
  | .derive phase kind parts => some (real.derive phase kind parts)
  | .sharedKeys phase keys => some (real.sharedKeys phase keys)
  | .copy values => some (real.copy values)
  | .history values => some (real.history values)
  | .digest salt history => some (real.digest salt history)
  | .streamKey _ => none
  | .coinKey tag label values => some (real.coinKey tag label values)
  | .expand key index => some (real.expand key index)
  | .voteSeed publicParam => some (real.voteSeed publicParam)
  | .voteTop leaves root => some (real.voteTop leaves root)
  | .voteBottom b tree => some (real.voteBottom b tree)

/-! ## The primitives of the claims -/

section Claims

open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput ofOutputLanes
  digestEquiv_eq_ofOutput bytes_ofOutputLanes queryLanes oracleHash)
open EthLib.Cryptography.Hash.Keccak (digestEquiv Lanes2 Lanes4 lanes4BytesEquiv lanesBytes)
open EthLib.Base (listEquivByteArray)

/-- The byte hash at each setup input is one query of the byte oracle at its setup bytes. -/
theorem romHash_setup_eq (aes : Aes) (q : SetupQuery C)
    (oa : OracleComp (unifSpec + HashSpec) Seed) (h : setupCall (romHash C aes) q = some oa) :
    oa = seedEquiv <$> (query (spec := unifSpec + HashSpec) (.inr (setupBytes q)) :
      OracleComp (unifSpec + HashSpec) _) := by
  cases q <;> simp only [setupCall, romHash, Hash.ofBytes, Option.some.injEq, reduceCtorEq] at h <;>
    subst h <;> rfl

/-- A stream of the byte hash is `aes` under the hash of its tagged key on the byte oracle. -/
theorem romHash_stream_eq (aes : Aes) (name : KeyName C) (key : Seed) (ρ idx position : ℕ) :
    (romHash C aes).stream name key ρ idx position =
      (fun v => aes.eval (keyOfDigest (halfOf 0 (seedEquiv v))) (ρ, idx, position))
        <$> (query (spec := unifSpec + HashSpec) (.inr (setupBytes (C := C) (.streamKey key))) :
          OracleComp (unifSpec + HashSpec) _) := by
  simp only [romHash, Hash.ofBytes]
  rfl

/-- Tag padding gives every setup input an underscore at the domain byte. -/
theorem setupBytes_byte (q : SetupQuery C) : (setupBytes q)[24]? = some 95 := by
  obtain ⟨rest, hq⟩ := setupBytes_tag q
  have hsize : (Tsig.tag (setupTagName q)).length = 32 :=
    Tsig.length_tag _ (by cases q <;> simp only [setupTagName] <;> decide)
  have hmem : Tsig.tag (setupTagName q) ∈ setupTags := by
    cases q <;> simp [setupTags, setupTagName]
  rw [hq, List.getElem?_append_left (by omega)]
  exact setupTags_byte _ hmem

/-- An input that starts with a tag other than a setup tag is no setup input. -/
private theorem tag_append_ne_setupBytes {name : String} (hname : name.toUTF8.size ≤ 32)
    (hnot : Tsig.tag name ∉ setupTags) (rest : List UInt8) (q : SetupQuery C) :
    Tsig.tag name ++ rest ≠ setupBytes q := by
  intro h
  obtain ⟨rest', hq⟩ := setupBytes_tag q
  have hsize : (Tsig.tag (setupTagName q)).length = 32 :=
    Tsig.length_tag _ (by cases q <;> simp only [setupTagName] <;> decide)
  have hmem : Tsig.tag (setupTagName q) ∈ setupTags := by
    cases q <;> simp [setupTags, setupTagName]
  rw [hq] at h
  exact hnot ((List.append_inj h (by rw [hsize, Tsig.length_tag _ hname])).1 ▸ hmem)

/-- A PRF input is no setup input. -/
theorem prfInput_ne_setupBytes (seed : Seed) (x : Tsig.Point) (q : SetupQuery C) :
    listEquivByteArray.symm (Tsig.prfInput seed x) ≠ setupBytes q := by
  change Tsig.tag "thlxmss-prf" ++ seed.bytes.toList ++ x.encode.bytes.toList ≠ _
  rw [List.append_assoc]
  exact tag_append_ne_setupBytes (by decide) (by decide +kernel) _ q

/-- A mask input is no setup input. -/
theorem maskInput_ne_setupBytes (key : Seed) (x : Tsig.Point) (message : Message)
    (J : C.Quorum) (q : SetupQuery C) :
    listEquivByteArray.symm (Tsig.maskInput key x message J) ≠ setupBytes q := by
  change Tsig.tag "thlxmss-mask" ++ key.bytes.toList ++ x.encode.bytes.toList ++
    message.bytes.toList ++ Tsig.quorumBytes J ≠ _
  simp only [List.append_assoc]
  exact tag_append_ne_setupBytes (by decide) (by decide +kernel) _ q

/-- The PRF tag has an underscore at the domain byte. -/
theorem prfInput_byte (seed : Seed) (x : Tsig.Point) :
    (listEquivByteArray.symm (Tsig.prfInput seed x))[24]? = some 95 := by
  change (Tsig.tag "thlxmss-prf" ++ seed.bytes.toList ++ x.encode.bytes.toList)[24]? = _
  rw [List.append_assoc, List.getElem?_append_left (by rw [Tsig.length_tag _ (by decide)]; omega)]
  decide +kernel

/-- The mask tag has an underscore at the domain byte. -/
theorem maskInput_byte (key : Seed) (x : Tsig.Point) (message : Message) (J : C.Quorum) :
    (listEquivByteArray.symm (Tsig.maskInput key x message J))[24]? = some 95 := by
  change (Tsig.tag "thlxmss-mask" ++ key.bytes.toList ++ x.encode.bytes.toList ++
    message.bytes.toList ++ Tsig.quorumBytes J)[24]? = _
  simp only [List.append_assoc]
  rw [List.getElem?_append_left (by rw [Tsig.length_tag _ (by decide)]; omega)]
  decide +kernel

/-- The address encoding places zero in the domain byte of every fixed MPC input. -/
theorem mpcInput_byte {input : HashInput} (h : MpcInput input) : input[24]? = some 0 := by
  rcases h with ⟨P, layer, e, i, mu, value, rfl⟩ | ⟨P, e, ρ, rfl⟩
  · exact lanesBytes_byte _ _ _ _ _
  · exact lanesBytes_byte _ _ _ _ _

/-- An underscore at the domain byte excludes an input from the fixed MPC table. -/
theorem not_mpcInput_of_byte {input : HashInput} (h : input[24]? = some 95) : ¬ MpcInput input :=
  fun hm => absurd (h.symm.trans (mpcInput_byte hm)) (by decide)

/-- A lanes call of the byte hash is one query of the byte oracle. -/
theorem romHash_lanes_eq (aes : Aes) (x : Array UInt64) :
    (romHash C aes).lanes x = ofOutputLanes <$>
      (query (spec := unifSpec + HashSpec) (.inr (lanesBytes x)) :
        OracleComp (unifSpec + HashSpec) _) := by
  rfl

/-- The PRF reads a digest from the byte oracle answer at its tagged seed and point. -/
theorem romHash_prf_eq (aes : Aes) (seed : Seed) (x : Tsig.Point) :
    (romHash C aes).prf seed x = (fun v => Lanes2.read ⟨(digestEquiv v).toArray⟩ 0) <$>
      (query (spec := unifSpec + HashSpec) (.inr (listEquivByteArray.symm
        (Tsig.prfInput seed x))) : OracleComp (unifSpec + HashSpec) _) := by
  simp only [romHash, Hash.ofBytes, Tsig.romHash, Tsig.Hash.ofBytes]
  rfl

/-- The mask reads a digest from the byte oracle answer at its tagged pair key, point, message
and quorum. -/
theorem romHash_mask_eq (aes : Aes) (key : Seed) (x : Tsig.Point) (message : Message)
    (J : C.Quorum) :
    (romHash C aes).mask key x message J = (fun v => Lanes2.read ⟨(digestEquiv v).toArray⟩ 0) <$>
      (query (spec := unifSpec + HashSpec) (.inr (listEquivByteArray.symm
        (Tsig.maskInput key x message J))) : OracleComp (unifSpec + HashSpec) _) := by
  simp only [romHash, Hash.ofBytes, Tsig.romHash, Tsig.Hash.ofBytes]
  rfl

end Claims

end ThresholdLeanXmss.Dkg
