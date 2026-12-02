module

public import ThresholdLeanXmss.Sign
public import EthLib.Cryptography.Proofs.HashSig.Oracle
public import EthLib.Cryptography.Proofs.Xmss.TweakableHash
public import EthLib.Base.Proofs.ByteList

/-!
# The hash inputs of the signing in bytes

Each hash input of the threshold signing as a byte string `HashInput`. A tagged input
of the threshold PRF or of a mask is never an input of `Th`, and two tag blocks give two inputs.
-/

@[expose] public section

set_option autoImplicit false

namespace ThresholdLeanXmss.Tsig

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashInput)
open EthLib.Cryptography.Hash.Keccak (lanesBytes)

variable {C : Committee} {m : Type → Type} [Monad m]

/-! ## The inputs -/

/-- The 16 bytes of a PRF point `A_prf(e, l, p)` or `A_rnd(e)`. -/
def Point.bytes (x : Point) : HashInput := x.encode.bytes.toList

/-- `tag_PRF ‖ seed_T ‖ x`. -/
def prfHashInput (seed : Seed) (x : Point) : HashInput := (prfInput seed x).data.toList

/-- `tag_MASK ‖ K_ij ‖ x ‖ m ‖ J`. -/
def maskHashInput (key : Seed) (x : Point) (message : Message) (J : C.Quorum) : HashInput :=
  (maskInput key x message J).data.toList

/-- The lanes `P ‖ A ‖ ρ ‖ 0^128` of the commitment `c_e`, with `A` the address `A_rnd(e)` at step
1. -/
def commitmentLanes (publicParam : PublicParam) (e : UInt32) (ρ : Digest) : Array UInt64 :=
  let address := tweak 7 1 (layerHi .bottom 0) e
  #[publicParam.lo, publicParam.hi, address.lo, address.hi, ρ.lo, ρ.hi, 0, 0]

/-- The lanes `P ‖ A_rnd(l, e) ‖ ρ ‖ M` of `R_0`, with `ρ = F(A_rnd(e))`. -/
def baseLanes (publicParam : PublicParam) (layer : Layer) (e : UInt32) (ρ : Digest)
    (message : Array UInt64) : Array UInt64 :=
  thInput publicParam (.rnd layer e) (ρ.toArray ++ message)

theorem prfHashInput_eq (seed : Seed) (x : Point) :
    prfHashInput seed x = tag "thlxmss-prf" ++ seed.bytes.toList ++ x.bytes := by
  simp [prfHashInput, prfInput, Point.bytes]

theorem maskHashInput_eq (key : Seed) (x : Point) (message : Message) (J : C.Quorum) :
    maskHashInput key x message J =
      tag "thlxmss-mask" ++ key.bytes.toList ++ x.bytes ++ message.bytes.toList ++ quorumBytes J := by
  simp [maskHashInput, maskInput, Point.bytes]

/-- `R_0` under `thresholdPrf` hashes `baseLanes` with `ρ = F(A_rnd(e))`. -/
theorem thresholdPrf_rnd (hash : Hash C m) (seeds : C.Term → Seed) (publicParam : PublicParam)
    (layer : Layer) (e : UInt32) (suffix : Array UInt64) :
    thresholdPrf hash seeds publicParam (.rnd layer e) suffix =
      (do hash.lanes (baseLanes publicParam layer e (← F hash seeds (.randomizer layer e)) suffix)) :=
  rfl

/-! ## The separation of the tagged inputs -/

/-- A tag block of a name of at most 32 bytes has 32 bytes. -/
theorem length_tag (name : String) (h : name.toUTF8.size ≤ 32) : (tag name).length = 32 := by
  simp only [tag, List.length_append, List.length_replicate, EthLib.Base.toList_eq_data_toList,
    Array.length_toList]
  exact Nat.add_sub_of_le h

/-- A tag block of a name with no zero byte has no zero byte. -/
theorem zero_notMem_tag (name : String) (h : (0 : UInt8) ∉ name.toUTF8.toList) :
    (0 : UInt8) ∉ tag name := by
  simp only [tag, List.mem_append, List.mem_replicate, not_or, not_and]
  exact ⟨h, fun _ => by decide⟩

/-- Byte 24 of a string of lanes whose lane 3 is zero is zero. -/
theorem getElem?_lanesBytes_24 (lanes : Array UInt64) (h : lanes[3]? = some 0) :
    (lanesBytes lanes)[24]? = some 0 := by
  have hsize : 3 < lanes.size := by
    rcases Nat.lt_or_ge 3 lanes.size with hlt | hge
    · exact hlt
    · simp [Array.getElem?_eq_none hge] at h
  have h3 : lanes[3] = 0 := by simpa [Array.getElem?_eq_getElem hsize] using h
  have hget := Hash.Keccak.getD_flatMap_bytesOfLane lanes.toList 3 0 (by decide)
  rw [show lanes.toList.getD 3 0 = 0 by simp [List.getD_eq_getElem?_getD, hsize, h3]] at hget
  have hlen : 24 < (lanesBytes lanes).length := by simp only [Hash.Keccak.length_lanesBytes]; omega
  have hlen' : 24 < (lanes.toList.flatMap Hash.Keccak.Internal.bytesOfLane).length := hlen
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen', Option.getD_some] at hget
  show (lanes.toList.flatMap Hash.Keccak.Internal.bytesOfLane)[24]? = some 0
  rw [List.getElem?_eq_getElem hlen', hget]
  rfl

/-- A tagged input is no string of lanes whose lane 3 is zero. -/
theorem tagged_ne_of_lane3 (name : String) (h32 : name.toUTF8.size ≤ 32)
    (h0 : (0 : UInt8) ∉ name.toUTF8.toList) (rest : HashInput) (lanes : Array UInt64)
    (h : lanes[3]? = some 0) : tag name ++ rest ≠ lanesBytes lanes := by
  intro heq
  have hbyte := getElem?_lanesBytes_24 lanes h
  rw [← heq, List.getElem?_append_left (by rw [length_tag name h32]; decide)] at hbyte
  exact zero_notMem_tag name h0 (List.mem_of_getElem? hbyte)

/-- A tagged input is never an input `P ‖ A ‖ M` of `Th`. It covers the derivations from the
seed, which hash `P ‖ A ‖ S ‖ suffix`. -/
theorem tagged_ne_thInput (name : String) (h32 : name.toUTF8.size ≤ 32)
    (h0 : (0 : UInt8) ∉ name.toUTF8.toList) (rest : HashInput) (publicParam : PublicParam)
    (address : Address) (payload : Array UInt64) :
    tag name ++ rest ≠ lanesBytes (thInput publicParam address payload) :=
  tagged_ne_of_lane3 name h32 h0 rest _ (by
    rw [thInput, Array.getElem?_append_left (by simp)]
    rfl)

/-- A tagged input is never the input of a commitment. -/
theorem tagged_ne_commitmentLanes (name : String) (h32 : name.toUTF8.size ≤ 32)
    (h0 : (0 : UInt8) ∉ name.toUTF8.toList) (rest : HashInput) (publicParam : PublicParam)
    (e : UInt32) (ρ : Digest) : tag name ++ rest ≠ lanesBytes (commitmentLanes publicParam e ρ) :=
  tagged_ne_of_lane3 name h32 h0 rest _ (by simp [commitmentLanes, tweak])

/-- Two inputs with tag blocks are equal only with equal tag blocks and equal rests. -/
theorem tagged_inj (a b : String) (ha : a.toUTF8.size ≤ 32) (hb : b.toUTF8.size ≤ 32)
    (rest rest' : HashInput) (h : tag a ++ rest = tag b ++ rest') : tag a = tag b ∧ rest = rest' :=
  List.append_inj h (by rw [length_tag a ha, length_tag b hb])

/-- The tag blocks of the PRF and of the masks differ. -/
theorem tag_prf_ne_tag_mask : tag "thlxmss-prf" ≠ tag "thlxmss-mask" := by decide +kernel

/-- An input of the PRF is no input of `Th`. -/
theorem prfHashInput_ne_thInput (seed : Seed) (x : Point) (publicParam : PublicParam)
    (address : Address) (payload : Array UInt64) :
    prfHashInput seed x ≠ lanesBytes (thInput publicParam address payload) := by
  rw [prfHashInput_eq, List.append_assoc]
  exact tagged_ne_thInput _ (by decide +kernel) (by decide +kernel) _ _ _ _

/-- An input of the PRF is no input of a mask. -/
theorem prfHashInput_ne_maskHashInput (seed key : Seed) (x x' : Point) (message : Message)
    (J : C.Quorum) : prfHashInput seed x ≠ maskHashInput key x' message J := by
  rw [prfHashInput_eq, maskHashInput_eq]
  simp only [List.append_assoc]
  exact fun h => tag_prf_ne_tag_mask (tagged_inj _ _ (by decide +kernel) (by decide +kernel) _ _ h).1

/-- A tagged input is not the input `"leanXMSS" ‖ S_0` of the scheme seed. The premise is that
the tag block and `"leanXMSS"` start with different bytes. -/
theorem tagged_ne_seedTag (name : String) (h32 : name.toUTF8.size ≤ 32)
    (h : (tag name).head? ≠ SEED_TAG.head?) (rest rest' : HashInput) : tag name ++ rest ≠ SEED_TAG ++ rest' := by
  intro heq
  have hne : tag name ≠ [] := fun h0 => by simpa [h0] using length_tag name h32
  have hseed : SEED_TAG ≠ [] := by decide
  have := congrArg List.head? heq
  rw [List.head?_append_of_ne_nil _ hne, List.head?_append_of_ne_nil _ hseed] at this
  exact h this

/-! ## The twelve tags of the Rust code -/

/-- The names of the twelve tag blocks of `src/`, namely `PRF`, `MASK`, `VOTE`, `COMMIT`, `DERIVE`,
`SHARED_KEYS`, `HISTORY`, `DIGEST`, `COPY`, `COIN`, `EXPAND` and `RSS_PRSS`. -/
def rustTagNames : List String :=
  ["thlxmss-prf", "thlxmss-mask", "thlxmss-vote", "thlxmss-commit", "thlxmss-derive", "thlxmss-shared-keys",
    "thlxmss-history", "thlxmss-digest", "thlxmss-copy", "thlxmss-coin", "thlxmss-expand", "rss-prss"]

/-- The twelve names have at most 32 bytes and no zero byte. Their blocks have 32 bytes, are
pairwise different and start with another byte than `"leanXMSS"`. -/
theorem rustTagNames_blocks : rustTagNames.length = 12 ∧ (rustTagNames.map tag).Nodup ∧
    ∀ name ∈ rustTagNames, name.toUTF8.size ≤ 32 ∧ (0 : UInt8) ∉ name.toUTF8.toList ∧
      (tag name).length = 32 ∧ (0 : UInt8) ∉ tag name ∧ (tag name).head? ≠ SEED_TAG.head? := by
  decide +kernel

/-- An input with one of the twelve tag blocks is no input of `Th`, no commitment input and no
input of the scheme seed. Two different blocks of the twelve give two different inputs. -/
theorem rustTag_separation {name : String} (hname : name ∈ rustTagNames) (rest rest' : HashInput) :
    (∀ publicParam address payload, tag name ++ rest ≠ lanesBytes (thInput publicParam address payload)) ∧
      (∀ publicParam e ρ, tag name ++ rest ≠ lanesBytes (commitmentLanes publicParam e ρ)) ∧
      tag name ++ rest ≠ SEED_TAG ++ rest' ∧
      ∀ other ∈ rustTagNames, other ≠ name → tag name ++ rest ≠ tag other ++ rest' := by
  obtain ⟨-, hnodup, hblocks⟩ := rustTagNames_blocks
  obtain ⟨h32, h0, -, -, hseed⟩ := hblocks name hname
  refine ⟨tagged_ne_thInput name h32 h0 rest, tagged_ne_commitmentLanes name h32 h0 rest,
    tagged_ne_seedTag name h32 hseed rest rest', fun other hother hne heq => hne ?_⟩
  have hblock := (tagged_inj name other h32 (hblocks other hother).1 rest rest' heq).1
  exact (List.inj_on_of_nodup_map hnodup hname hother hblock).symm

end ThresholdLeanXmss.Tsig
