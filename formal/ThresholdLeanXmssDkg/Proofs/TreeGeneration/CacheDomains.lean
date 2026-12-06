module

public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.HashDomains
public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.CeremonyGame

/-!
# Domain separation from the fixed hash table

The initial table contains MPC hash inputs and top commitments. Domain tags exclude PRF, mask,
stream and setup inputs.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.Hash.Keccak (lanesBytes)
open EthLib.Base (listEquivByteArray)
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

variable {C : Committee}

/-- Every input of the initial table has zero in the domain byte of the address. -/
private theorem baseMpcInput_byte {input : HashInput} (h : BaseMpcInput input) : input[24]? = some 0 := by
  rcases h with h | ⟨P, e, ρ, rfl⟩
  · exact mpcInput_byte h
  · exact lanesBytes_commitment_byte P .top e ρ

/-- An underscore in the domain byte separates a tagged input from the initial table. -/
private theorem not_baseMpcInput_of_byte {input : HashInput} (h : input[24]? = some 95) :
    ¬ BaseMpcInput input :=
  fun hm => absurd (h.symm.trans (baseMpcInput_byte hm)) (by decide)

/-- The initial table contains no PRF input. -/
theorem baseCache_prfInput (Th : HashInput → HashOutput) (seed : Seed) (x : Tsig.Point) :
    baseCache Th (listEquivByteArray.symm (Tsig.prfInput seed x)) = none := by
  simp [baseCache, QueryCache.ofFn_apply, not_baseMpcInput_of_byte (prfInput_byte seed x)]

/-- The initial table contains no mask input. -/
theorem baseCache_maskInput (Th : HashInput → HashOutput) (key : Seed) (x : Tsig.Point)
    (message : Message) (J : C.Quorum) :
    baseCache Th (listEquivByteArray.symm (Tsig.maskInput key x message J)) = none := by
  simp [baseCache, QueryCache.ofFn_apply, not_baseMpcInput_of_byte (maskInput_byte key x message J)]

/-- The initial table contains no stream key input. -/
theorem baseCache_streamKeyInput (Th : HashInput → HashOutput) (key : Seed) :
    baseCache Th (listEquivByteArray.symm (streamKeyInput key)) = none := by
  simp [baseCache, QueryCache.ofFn_apply, not_baseMpcInput_of_byte (streamKeyInput_byte24 key)]

/-- The initial table contains no setup input. -/
theorem baseCache_setupBytes (Th : HashInput → HashOutput) (q : SetupQuery C) :
    baseCache Th (setupBytes q) = none := by
  simp [baseCache, QueryCache.ofFn_apply, not_baseMpcInput_of_byte (setupBytes_byte q)]

/-- A tweakable hash input with a non-chain address lies outside the initial table. -/
theorem not_baseMpcInput_lanesBytes_thInput (publicParam : PublicParam) {address : Address}
    (h1 : address.tau.val ≠ 1) (payload : Array UInt64) :
    ¬ BaseMpcInput (lanesBytes (thInput publicParam address payload)) := by
  rintro (h | ⟨P, e, ρ, h⟩)
  · exact not_mpcInput_lanesBytes_thInput publicParam h1 payload h
  · have hx := congrArg (fun x : Array UInt64 => x[2]?)
      (EthLib.Cryptography.Hash.Keccak.lanesBytes_injective h)
    simp only [thInput_eq_cons, List.getElem?_toArray, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.some.injEq] at hx
    exact encode_lo_ne_commitment address .top e hx

end ThresholdLeanXmss.Dkg.TreeGeneration
