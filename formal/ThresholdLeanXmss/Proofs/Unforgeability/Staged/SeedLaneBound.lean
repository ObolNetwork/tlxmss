module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SeedLane

/-!
# Proofs: the bound of the lane of the seeds from two bounds on the guesses

A forged opening is one more hash call of the adversary, at the commitment input that the verifier
reads. So the lane of an adversary with `q` own hash calls costs the guesses of an adversary with
`q + 1` own hash calls.

The reduction assumes the hidden-guess bound and the commitment-match bound.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LeanXmssStaged

open EthLib EthLib.Cryptography EthLib.Cryptography.Xmss

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashInput HashOutput ofOutputLanes)
open EthLib.Cryptography.Hash.Keccak (lanesBytes)

/-! ## The two kinds of guesses -/

/-- A hash call of the adversary at a point of a seed that it did not see.

The point is the commitment or the bottom base of key `e` with its seed, before `e` was opened.
It can also be the top base of key `b` with its top seed, before bottom tree `b` was given. -/
def HiddenGuess (key : IdealKey) (publicKey : PublicKeyA) (trace : List Event) : Prop :=
  ∃ before input output after, trace = before ++ Event.hash input output :: after ∧
    ((∃ e : UInt32, input = commitmentInput publicKey.publicKey.publicParam e (key.seed .bottom e) ∧
        ¬ Opened before e) ∨
      (∃ (e : UInt32) (suffix : Array UInt64),
        input = baseInput key.publicParam .bottom e (key.seed .bottom e) suffix ∧ ¬
            Opened before e) ∨
      (∃ (b : Fin (2 ^ LAYER_HEIGHT)) (suffix : Array UInt64),
        input = baseInput publicKey.publicKey.publicParam .top (UInt32.ofNat b.val)
          (key.seed .top (UInt32.ofNat b.val)) suffix ∧ ¬ TreeGiven before b))

/-- A hash call of the adversary at the commitment input of key `e` with another seed, whose
answer is the public commitment of `e`. -/
def CommitmentMatch (key : IdealKey) (publicKey : PublicKeyA) (trace : List Event) : Prop :=
  ∃ before input output after, trace = before ++ Event.hash input output :: after ∧
    ∃ (e : UInt32) (seed : Digest), seed ≠ key.seed .bottom e ∧
      input = commitmentInput publicKey.publicKey.publicParam e seed ∧
      publicKey.commitments[e.toNat]? = some (halfOf 0 (ofOutputLanes output))

/-- A guess of a seed is a hidden guess or a match of a commitment. -/
theorem seedGuess_iff (key : IdealKey) (publicKey : PublicKeyA) (trace : List Event) :
    SeedGuess key publicKey trace ↔
      HiddenGuess key publicKey trace ∨ CommitmentMatch key publicKey trace := by
  constructor
  · rintro ⟨before, input, output, after, htrace, h | h | h | h⟩
    · exact .inl ⟨before, input, output, after, htrace, .inl h⟩
    · exact .inr ⟨before, input, output, after, htrace, h⟩
    · exact .inl ⟨before, input, output, after, htrace, .inr (.inl h)⟩
    · exact .inl ⟨before, input, output, after, htrace, .inr (.inr h)⟩
  · rintro (⟨before, input, output, after, htrace, h | h | h⟩ |
      ⟨before, input, output, after, htrace, h⟩)
    · exact ⟨before, input, output, after, htrace, .inl h⟩
    · exact ⟨before, input, output, after, htrace, .inr (.inr (.inl h))⟩
    · exact ⟨before, input, output, after, htrace, .inr (.inr (.inr h))⟩
    · exact ⟨before, input, output, after, htrace, .inr (.inl h)⟩

/-! ## One hash input tests one seed -/

/-- The first lane of the address of a commitment is `e + 2^32 hi_0(0) + 2^56 (7 + 32)`. -/
theorem toNat_commitmentAddress_lo (e : UInt32) :
    (commitmentAddress e).lo.toNat =
      e.toNat + 2 ^ 32 * (layerHi .bottom 0).val + 2 ^ 56 * (7 + 32 * 1) := by
  have hlo : e.toNat < 2 ^ 32 := e.toNat_lt_size
  have hhi := (layerHi .bottom 0).isLt
  simp only [commitmentAddress, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_ofNat',
    UInt32.toNat_toUInt64]
  generalize e.toNat = a at *
  generalize (layerHi .bottom 0).val = b at *
  rw [Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]
  simp only [show UInt64.toNat 32 = 32 from rfl, show UInt64.toNat 56 = 56 from rfl,
    Nat.reduceMod]
  rw [Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega),
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)]
  rw [Nat.or_comm a, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.or_comm,
    ← Nat.shiftLeft_add_eq_or_of_lt (by rw [Nat.shiftLeft_eq]; omega)]
  simp only [Nat.shiftLeft_eq]
  omega

/-- No address of leanXMSS has the encoding of a commitment address, since its `mu` is 1. -/
theorem encode_ne_commitmentAddress (address : Address) (e : UInt32) :
    address.encode ≠ commitmentAddress e := by
  intro h
  have hlo := congrArg (fun x => x.lo.toNat) h
  simp only [Address.toNat_encode_lo, toNat_commitmentAddress_lo] at hlo
  have := address.lo.toNat_lt_size
  have := address.hi.isLt
  have := e.toNat_lt_size
  have := (layerHi .bottom 0).isLt
  have := address.tau.isLt
  have := address.mu.isLt
  simp only [UInt32.size] at *
  have htau : address.tau.val + 32 * address.mu.val = 7 + 32 * 1 := by omega
  cases address <;> simp [Address.tau, Address.mu] at htau
  omega

/-- A commitment input is no input of a tweakable hash of leanXMSS. -/
theorem commitmentInput_ne_thInput (publicParam publicParam' : PublicParam) (e : UInt32)
    (seed : Digest) (address : Address) (payload : Array UInt64) :
    commitmentInput publicParam e seed ≠ lanesBytes (thInput publicParam' address payload) := by
  intro h
  have h' : #[publicParam.lo, publicParam.hi, (commitmentAddress e).lo, (commitmentAddress e).hi] ++
      #[seed.lo, seed.hi, 0, 0] =
      #[publicParam'.lo, publicParam'.hi, address.encode.lo, address.encode.hi] ++ payload := by
    simpa [commitmentInput, thInput] using Hash.Keccak.lanesBytes_injective h
  obtain ⟨hprefix, -⟩ := Array.append_inj h' rfl
  simp only [List.toArray, Array.mk.injEq, List.cons.injEq, and_true] at hprefix
  refine encode_ne_commitmentAddress address e ?_
  cases hA : address.encode
  cases hC : commitmentAddress e
  rw [hA, hC] at hprefix
  simp_all

/-- A commitment input fixes its key and its seed. -/
theorem commitmentInput_inj {publicParam publicParam' : PublicParam} {e e' : UInt32}
    {seed seed' : Digest}
    (h : commitmentInput publicParam e seed = commitmentInput publicParam' e' seed') :
    e = e' ∧ seed = seed' := by
  have h := Hash.Keccak.lanesBytes_injective h
  simp only [List.toArray, Array.mk.injEq, List.cons.injEq] at h
  obtain ⟨-, -, he, -, hlo, hhi, -⟩ := h
  refine ⟨?_, by cases seed; cases seed'; simp_all⟩
  have he := congrArg UInt64.toNat he
  simp only [toNat_commitmentAddress_lo] at he
  exact UInt32.toNat_inj.mp (by omega)

/-- A base input fixes its layer, its key and its seed. -/
theorem baseInput_inj {publicParam publicParam' : PublicParam} {layer layer' : Layer}
    {e e' : UInt32} {seed seed' : Digest} {suffix suffix' : Array UInt64}
    (h : baseInput publicParam layer e seed suffix = baseInput publicParam' layer' e'
        seed' suffix') :
    layer = layer' ∧ e = e' ∧ seed = seed' := by
  obtain ⟨-, haddress, hpayload⟩ := thInput_inj (Hash.Keccak.lanesBytes_injective h)
  cases haddress
  refine ⟨rfl, rfl, ?_⟩
  cases seed
  cases seed'
  simp only [Hash.Keccak.Lanes2.toArray] at hpayload
  obtain ⟨hprefix, -⟩ := Array.append_inj hpayload rfl
  simp only [List.toArray, Array.mk.injEq, List.cons.injEq, and_true] at hprefix
  simp only [hprefix]

/-! ## The eager signer opens with the seed of the key -/

/-- `tree` keeps the ideal key. -/
theorem answerA_tree_key (st : StateA) (b : Fin (2 ^ LAYER_HEIGHT))
    (result : Option AnswerA × StateA)
    (h : result ∈ support (answerA Unforgeability.H st (.tree b) :
      OracleComp XmssSecurity.HashSpec _)) : result.2.key = st.key := by
  simp only [answerA, mem_support_bind_iff] at h
  obtain ⟨⟨tree, secretKey⟩, -, h⟩ := h
  split at h
  · rw [support_pure, Set.mem_singleton_iff] at h
    subst h
    rfl
  · obtain ⟨ends, -, h⟩ := (mem_support_bind_iff _ _ _).1 h
    rw [support_pure, Set.mem_singleton_iff] at h
    subst h
    rfl

/-- A binding keeps the ideal key. -/
theorem bindWith_key (st : StateE) (leafIndex : LeafIndex) (message : Message) (next : StateE)
    (h : next ∈ support (st.bindWith (search Unforgeability.H) leafIndex message :
      OracleComp XmssSecurity.HashSpec _)) : next.key = st.key := by
  simp only [StateE.bindWith] at h
  split at h
  · rw [support_pure, Set.mem_singleton_iff] at h
    subst h
    rfl
  · obtain ⟨found, -, h⟩ := (mem_support_bind_iff _ _ _).1 h
    rw [support_pure, Set.mem_singleton_iff] at h
    subst h
    rfl

/-- The eager signer keeps the ideal key, and an opening gives the seed of its leaf index. -/
theorem answerEager_support (st : StateE) (request : RequestA) (result : Option AnswerA × StateE)
    (h : result ∈ support (answerEager Unforgeability.H st request :
      OracleComp XmssSecurity.HashSpec _)) :
    result.2.key = st.key ∧ ∀ e m answer, request = .opening e m → result.1 = some answer →
      answer = .opening e (st.key.seed .bottom e) := by
  cases request with
  | tree b =>
      simp only [answerEager, answerEagerWith, mem_support_bind_iff] at h
      obtain ⟨⟨answer, next⟩, hnext, h⟩ := h
      rw [support_pure, Set.mem_singleton_iff] at h
      subst h
      exact ⟨answerA_tree_key st.toStateA b _ hnext, fun _ _ _ h => nomatch h⟩
  | opening leafIndex message =>
      simp only [answerEager, answerEagerWith] at h
      split at h
      · rw [support_pure, Set.mem_singleton_iff] at h
        subst h
        exact ⟨rfl, fun _ _ _ _ h => nomatch h⟩
      · obtain ⟨next, hnext, h⟩ := (mem_support_bind_iff _ _ _).1 h
        rw [support_pure, Set.mem_singleton_iff] at h
        subst h
        refine ⟨bindWith_key st leafIndex message next hnext, fun e m answer hreq hanswer => ?_⟩
        cases hreq
        cases hanswer
        rfl
  | find leafIndex message =>
      simp only [answerEager, answerEagerWith] at h
      split at h <;>
      · rw [support_pure, Set.mem_singleton_iff] at h
        subst h
        exact ⟨rfl, fun _ _ _ h => nomatch h⟩
  | sign leafIndex message =>
      simp only [answerEager, answerEagerWith] at h
      split at h
      · rw [support_pure, Set.mem_singleton_iff] at h
        subst h
        exact ⟨rfl, fun _ _ _ h => nomatch h⟩
      · obtain ⟨next, hnext, h⟩ := (mem_support_bind_iff _ _ _).1 h
        obtain ⟨⟨signed, secretKey⟩, -, h⟩ := (mem_support_bind_iff _ _ _).1 h
        rw [support_pure, Set.mem_singleton_iff] at h
        subst h
        exact ⟨bindWith_key st leafIndex message next hnext, fun _ _ _ h => nomatch h⟩

/-! ## The forged opening as one more hash call -/

/-- The check of a forged opening is one hash call at its commitment input. -/
theorem checkForgery_opening (publicKey : PublicKeyA) (forgery : SufCma.Forgery Message AnswerA)
    (log : QueryLog (SufCma.SigningSpec RequestA AnswerA)) (e : LeafIndex) (seed : Digest)
    (h : forgery.signature = .opening e seed) :
    SufCma.checkForgery schemeEager publicKey (forgery, log) =
      (fun output => decide (AdmissibleA log ∧ ¬ SufCma.Returned schemeEager log forgery) &&
        decide (forgery.message = ⟨0, 0, 0, 0⟩ ∧
          publicKey.commitments[e.toNat]? = some (halfOf 0 (ofOutputLanes output)))) <$>
        (liftM ((unifSpec + XmssSecurity.HashSpec).query
          (.inr (commitmentInput publicKey.publicKey.publicParam e seed))) :
            OracleComp (unifSpec + XmssSecurity.HashSpec) HashOutput) := by
  simp only [SufCma.checkForgery, h, schemeEager, schemeA, verifyA, commitment_eq]
  simp [HashSig.oracleHash, map_eq_bind_pure_comp]
  rfl

end LeanXmssStaged
