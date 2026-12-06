module

public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.Facts
public import ThresholdLeanXmssDkg.Proofs.Mpc.CopyQueries.CopyCount
public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.LayoutProof

/-!
# The domain tags of the hash inputs

Each hash input of the framework is a byte string at its call.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.Hash.Keccak (lanesBytes)
open EthLib.Base (listEquivByteArray)
open OracleComp OracleSpec

variable {C : Committee}

/-!
## The domain byte
-/

/-- Different domain bytes distinguish two hash inputs. -/
theorem ne_of_byte24 {a b : HashInput} {x y : UInt8} (ha : a[24]? = some x) (hb : b[24]? = some y)
    (hxy : x ≠ y) : a ≠ b := by
  rintro rfl
  exact hxy (Option.some_inj.mp (ha.symm.trans hb))

/-- A tweakable hash input places the public parameter and address lanes before the payload. -/
theorem thInput_eq_cons (publicParam : PublicParam) (address : Address) (payload : Array UInt64) :
    thInput publicParam address payload =
      ⟨publicParam.lo :: publicParam.hi :: address.encode.lo :: address.encode.hi ::
        payload.toList⟩ := by
  apply Array.toList_inj.mp
  simp [thInput]

/-- For a short name, tag padding puts an underscore at the domain byte. -/
private theorem tag_append_byte24 (name : String) (h : name.toUTF8.size ≤ 24) (rest : List UInt8) :
    (Tsig.tag name ++ rest)[24]? = some 95 := by
  have hlen := Tsig.length_tag name (by omega)
  have hsz : name.toUTF8.toList.length = name.toUTF8.size := by
    rw [EthLib.Base.toList_eq_data_toList, Array.length_toList]; rfl
  rw [List.getElem?_append_left (by omega)]
  unfold Tsig.tag
  rw [List.getElem?_append_right (by omega), List.getElem?_replicate]
  split_ifs with hk
  · rfl
  · omega

/-- A difference within the fixed-length tags distinguishes the two tagged inputs. -/
theorem tag_append_ne {a b : String} (ha : a.toUTF8.size ≤ 32) (hb : b.toUTF8.size ≤ 32) {k : ℕ}
    (hk : k < 32) (hab : (Tsig.tag a)[k]? ≠ (Tsig.tag b)[k]?) (r s : List UInt8) :
    Tsig.tag a ++ r ≠ Tsig.tag b ++ s := fun h => hab (by
  have e : (Tsig.tag a ++ r)[k]? = (Tsig.tag b ++ s)[k]? := by rw [h]
  rwa [List.getElem?_append_left (by rw [Tsig.length_tag a ha]; exact hk),
    List.getElem?_append_left (by rw [Tsig.length_tag b hb]; exact hk)] at e)

/-- Tag padding puts an underscore at the domain byte of a stream key input. -/
theorem streamKeyInput_byte24 (key : Seed) :
    (listEquivByteArray.symm (streamKeyInput key))[24]? = some 95 :=
  tag_append_byte24 "rss-prss" (by decide) _

/-- Byte 24 of a lane input of `Th` is zero. It is the low byte of the high lane of the address,
and that lane is zero. -/
theorem lanesBytes_thInput_byte (publicParam : PublicParam) (address : Address)
    (payload : Array UInt64) : (lanesBytes (thInput publicParam address payload))[24]? = some 0 := by
  rw [thInput_eq_cons, lanesBytes_byte]
  rfl

/-- The high address lane puts zero at the domain byte of a commitment in either layer. The
initial table includes the top commitments as well as the bottom commitments. -/
theorem lanesBytes_commitment_byte (publicParam : PublicParam) (layer : Layer) (e : UInt32)
    (ρ : Digest) :
    (lanesBytes #[publicParam.lo, publicParam.hi, (Tsig.tweak 7 1 (layerHi layer 0) e).lo,
      (Tsig.tweak 7 1 (layerHi layer 0) e).hi, ρ.lo, ρ.hi, 0, 0])[24]? = some 0 :=
  lanesBytes_byte _ _ _ _ _

/-! ## A lane input of `Th` is no tagged input -/

section Lanes

variable (publicParam : PublicParam) (address : Address) (payload : Array UInt64)

/-- A lane input of `Th` is no setup input, also no stream key input and no copy input. -/
theorem lanesBytes_thInput_ne_setupBytes (q : SetupQuery C) :
    lanesBytes (thInput publicParam address payload) ≠ setupBytes q :=
  ne_of_byte24 (lanesBytes_thInput_byte publicParam address payload) (setupBytes_byte q) (by decide)

/-- A lane input of `Th` is no PRF input. -/
theorem lanesBytes_thInput_ne_prfInput (seed : Seed) (x : Tsig.Point) :
    lanesBytes (thInput publicParam address payload) ≠
      listEquivByteArray.symm (Tsig.prfInput seed x) :=
  ne_of_byte24 (lanesBytes_thInput_byte publicParam address payload) (prfInput_byte seed x)
    (by decide)

/-- A lane input of `Th` is no mask input. -/
theorem lanesBytes_thInput_ne_maskInput (key : Seed) (x : Tsig.Point) (message : Message)
    (J : C.Quorum) :
    lanesBytes (thInput publicParam address payload) ≠
      listEquivByteArray.symm (Tsig.maskInput key x message J) :=
  ne_of_byte24 (lanesBytes_thInput_byte publicParam address payload)
    (maskInput_byte key x message J) (by decide)

/-- A lane input of `Th` is no stream key input. -/
private theorem lanesBytes_thInput_ne_streamKeyInput (key : Seed) :
    lanesBytes (thInput publicParam address payload) ≠
      listEquivByteArray.symm (streamKeyInput key) :=
  ne_of_byte24 (lanesBytes_thInput_byte publicParam address payload) (streamKeyInput_byte24 key)
    (by decide)

end Lanes

/-! ## A lane input of `Th` against the table -/

/-- Equal first address lanes have equal type bytes. -/
private theorem typeByte_eq_of_encode_lo {a b : Address} (h : a.encode.lo = b.encode.lo) :
    a.tau.val + 32 * a.mu.val = b.tau.val + 32 * b.mu.val := by
  have e := congrArg UInt64.toNat h
  rw [Address.toNat_encode_lo, Address.toNat_encode_lo] at e
  have : a.lo.toNat < 2 ^ 32 := a.lo.toNat_lt_size
  have : b.lo.toNat < 2 ^ 32 := b.lo.toNat_lt_size
  have := a.hi.isLt
  have := b.hi.isLt
  omega

/-- The commitment type byte separates its first lane from every signing address. -/
theorem encode_lo_ne_commitment (a : Address) (layer : Layer) (e : UInt32) :
    a.encode.lo ≠ (Tsig.tweak 7 1 (layerHi layer 0) e).lo := by
  intro h
  have e1 := congrArg UInt64.toNat h
  rw [Address.toNat_encode_lo, Tprf.toNat_tweak_lo _ _ _ _ (by norm_num)] at e1
  have : a.lo.toNat < 2 ^ 32 := a.lo.toNat_lt_size
  have : e.toNat < 2 ^ 32 := e.toNat_lt_size
  have := a.hi.isLt
  have := (layerHi layer 0).isLt
  have htype : a.tau.val + 32 * a.mu.val = 7 + 32 * 1 := by omega
  cases a <;> simp [Address.tau, Address.mu] at htype
  omega

/-- The address type byte separates a non-chain tweakable hash input from the fixed MPC table.
-/
theorem not_mpcInput_lanesBytes_thInput (publicParam : PublicParam) {address : Address}
    (h1 : address.tau.val ≠ 1) (payload : Array UInt64) :
    ¬ MpcInput (lanesBytes (thInput publicParam address payload)) := by
  rintro (⟨P, layer, e, i, mu, value, h⟩ | ⟨P, e, ρ, h⟩)
  · have hx := congrArg (fun x : Array UInt64 => x[2]?)
      (EthLib.Cryptography.Hash.Keccak.lanesBytes_injective h)
    simp only [thInput_eq_cons, List.getElem?_toArray, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.some.injEq] at hx
    have htype := typeByte_eq_of_encode_lo hx
    have hchain : (Address.chain layer e mu).tau.val = 1 := rfl
    have := address.tau.isLt
    omega
  · have hx := congrArg (fun x : Array UInt64 => x[2]?)
      (EthLib.Cryptography.Hash.Keccak.lanesBytes_injective h)
    simp only [thInput_eq_cons, List.getElem?_toArray, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.some.injEq] at hx
    exact encode_lo_ne_commitment address .bottom e hx

/-! ## The PRF, the masks and the stream keys -/

/-- A PRF input is no stream key input. -/
theorem prfInput_ne_streamKeyInput (seed : Seed) (x : Tsig.Point) (key : Seed) :
    listEquivByteArray.symm (Tsig.prfInput seed x) ≠ listEquivByteArray.symm (streamKeyInput key) := by
  change Tsig.tag "thlxmss-prf" ++ seed.bytes.toList ++ x.encode.bytes.toList ≠ _
  rw [List.append_assoc]
  exact tag_append_ne (by decide) (by decide) (k := 0) (by decide) (by decide +kernel) _ _

/-- A mask input is no stream key input. -/
theorem maskInput_ne_streamKeyInput (key : Seed) (x : Tsig.Point) (message : Message)
    (J : C.Quorum) (key' : Seed) :
    listEquivByteArray.symm (Tsig.maskInput key x message J) ≠
      listEquivByteArray.symm (streamKeyInput key') :=
by
  change Tsig.tag "thlxmss-mask" ++ key.bytes.toList ++ x.encode.bytes.toList ++
    message.bytes.toList ++ Tsig.quorumBytes J ≠ _
  simp only [List.append_assoc]
  exact tag_append_ne (by decide) (by decide) (k := 0) (by decide) (by decide +kernel) _ _

/-! ## The seed generation and the ceremonies -/

/-- **A seed generation query** encodes a setup input in the seed generation phase or the seed
vote. -/
def SeedGenQuery : SetupQuery C → Prop
  | .commit phase _ _ _ => phase = .seedGen
  | .derive phase _ _ => phase = .seedGen
  | .sharedKeys phase _ => phase = .seedGen
  | .voteSeed _ => True
  | _ => False

/-- The byte immediately after a fixed-length tag is the first payload byte. -/
private theorem tag_append_byte32 {name : String} (h : name.toUTF8.size ≤ 32) (b : UInt8)
    (rest : List UInt8) : (Tsig.tag name ++ b :: rest)[32]? = some b := by
  rw [List.getElem?_append_right (by rw [Tsig.length_tag name h]), Tsig.length_tag name h]
  rfl

private theorem phaseByte_ne_of_seedGen {p p' : Phase} (hp : p = .seedGen) (hp' : ¬ p' = .seedGen) :
    phaseByte p ≠ phaseByte p' := by
  subst hp
  cases p' <;> simp_all [phaseByte]

/-- The tag, phase byte or vote kind distinguishes seed generation calls from all other setup
calls. -/
private theorem setupBytes_ne_of_seedGenQuery {q q' : SetupQuery C} (hq : SeedGenQuery q)
    (hq' : ¬ SeedGenQuery q') : setupBytes q ≠ setupBytes q' := by
  intro h
  obtain ⟨rest, hr⟩ := setupBytes_tag q
  obtain ⟨rest', hr'⟩ := setupBytes_tag q'
  have hsize : ∀ q : SetupQuery C, (setupTagName q).toUTF8.size ≤ 32 := fun q => by
    cases q <;> simp only [setupTagName] <;> decide
  have htag : Tsig.tag (setupTagName q) = Tsig.tag (setupTagName q') :=
    (List.append_inj (hr ▸ hr' ▸ h)
      (by rw [Tsig.length_tag _ (hsize q), Tsig.length_tag _ (hsize q')])).1
  have h32 : (setupBytes q)[32]? = (setupBytes q')[32]? := by rw [h]
  clear hr hr' rest rest'
  cases q <;> cases q' <;> simp only [SeedGenQuery, not_true_eq_false] at hq hq' <;>
    simp only [setupTagName] at htag
  all_goals first
    | exact absurd htag (by decide +kernel)
    | (simp only [setupBytes, commitBytes, deriveBytes, sharedKeysBytes, voteSeedBytes, voteTopBytes,
        voteBottomBytes, List.append_assoc, List.cons_append, List.nil_append] at h32
       rw [tag_append_byte32 (by decide), tag_append_byte32 (by decide)] at h32
       first
         | exact phaseByte_ne_of_seedGen hq hq' (Option.some_inj.mp h32)
         | exact absurd h32 (by decide))

/-- **A ceremony or signing input** encodes a lane hash, fixed-table entry, PRF, mask or setup
call outside seed generation. -/
def CeremonyOrSigningInput (C : Committee) (b : HashInput) : Prop :=
  (∃ publicParam address payload, b = lanesBytes (thInput publicParam address payload)) ∨
    MpcInput b ∨ (∃ seed x, b = listEquivByteArray.symm (Tsig.prfInput seed x)) ∨
    (∃ (key : Seed) (x : Tsig.Point) (message : Message) (J : C.Quorum),
      b = listEquivByteArray.symm (Tsig.maskInput key x message J)) ∨
    ∃ q : SetupQuery C, ¬ SeedGenQuery q ∧ b = setupBytes q

/-- No hash input of a ceremony or of the signing is a point of the seed generation. -/
theorem seedGenQuery_not_ceremonyOrSigningInput {q : SetupQuery C} (hq : SeedGenQuery q) :
    ¬ CeremonyOrSigningInput C (setupBytes q) := by
  rintro (⟨publicParam, address, payload, h⟩ | h | ⟨seed, x, h⟩ | ⟨key, x, message, J, h⟩ |
    ⟨q', hq', h⟩)
  · exact lanesBytes_thInput_ne_setupBytes publicParam address payload q h.symm
  · exact not_mpcInput_of_byte (setupBytes_byte q) h
  · exact prfInput_ne_setupBytes seed x q h.symm
  · exact maskInput_ne_setupBytes key x message J q h.symm
  · exact setupBytes_ne_of_seedGenQuery hq hq' h

/-- A public step calls `H` only at the lane inputs `ok'`, if it calls it only at the lane inputs
`ok` and `ok` implies `ok'`. -/
theorem Instr.Admissible.mono {P : Type} {ok ok' : Array UInt64 → Prop} {i : Instr P}
    (h : i.Admissible ok) (hok : ∀ x, ok x → ok' x) : i.Admissible ok' := by
  cases i with
  | «public» step =>
    intro pub
    apply (allQueriesSatisfy_def _ _).mp
    exact (h.publicQueries pub).mono hok
  | _ => trivial

/-- A public step that calls `H` only at the lane inputs `ok` calls, in the proof world, only the
byte oracle, and only at the bytes of such lane inputs. -/
theorem publicImpl_allQueries (aes : Aes) (D : Coalition C) {ok : Array UInt64 → Prop} {α : Type}
    (oa : OracleComp PublicSpec α) (h : AllQueriesSatisfy oa ok) :
    AllQueriesSatisfy (simulateQ (publicImpl (hiddenHash (romHash C aes) D).toHash) oa)
      (WorldCounted (hs := HashSpec) (C := C) fun b => ∃ x, ok x ∧ b = lanesBytes x) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t f ih =>
    rw [allQueriesSatisfy_query_bind_iff] at h
    rw [simulateQ_query_bind]
    change AllQueriesSatisfy (Dkg.liftStreams (C := C) ((romHash C aes).lanes t) >>= _) _
    rw [liftStreams_lanes, bind_assoc, allQueriesSatisfy_query_bind_iff]
    refine ⟨⟨t, h.1, rfl⟩, fun u => ?_⟩
    rw [pure_bind]
    exact ih _ (h.2 _)

end ThresholdLeanXmss.Mpc

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.Hash.Keccak (lanesBytes)
open EthLib.Base (listEquivByteArray)
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

variable {C : Committee}

/-!
## Public hash calls of tree generation
-/

/-- The public step of `treeGen` asks `H` at no PRF input, no mask input, no setup input and no
stream key input. Each of its inputs is a leaf or node input of `Th` (`treeGen_admissible`). -/
theorem treeGen_admissible_untagged (circuits : RowCircuits) (size : ℕ) (publicParam : PublicParam)
    (tree : Tree) (count : ℕ) :
    ∀ i ∈ treeGen (C := C) circuits size publicParam tree count, i.Admissible fun input =>
      (∀ seed x, lanesBytes input ≠ listEquivByteArray.symm (Tsig.prfInput seed x)) ∧
      (∀ (key : Seed) (x : Tsig.Point) (message : Message) (J : C.Quorum),
        lanesBytes input ≠ listEquivByteArray.symm (Tsig.maskInput key x message J)) ∧
      (∀ q : SetupQuery C, lanesBytes input ≠ setupBytes q) ∧
      (∀ key, lanesBytes input ≠ listEquivByteArray.symm (streamKeyInput key)) := by
  intro i hi
  refine (treeGen_admissible circuits size publicParam tree count i hi).mono fun input h => ?_
  obtain ⟨address, payload, rfl⟩ : ∃ address payload,
      input = thInput publicParam address payload := by
    rcases h with ⟨e, payload, rfl⟩ | ⟨level, index, payload, rfl⟩
    · exact ⟨_, payload, rfl⟩
    · exact ⟨_, payload, rfl⟩
  exact ⟨lanesBytes_thInput_ne_prfInput publicParam address payload,
    lanesBytes_thInput_ne_maskInput publicParam address payload,
    lanesBytes_thInput_ne_setupBytes publicParam address payload,
    lanesBytes_thInput_ne_streamKeyInput publicParam address payload⟩

end ThresholdLeanXmss.Dkg.TreeGeneration
