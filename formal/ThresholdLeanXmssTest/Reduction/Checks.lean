module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.ProgramFacts

/-!
# Checks of the programs and of the statements

Small facts that test the two programs and the named statements against bad variants. The facts of
the programs that a proof uses are in `ProgramFacts.lean`.

- Each lemma of the part "Bad variants" names the statement that a bad reduction or a bad scheme
  makes false.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open LeanXmssStaged (RequestA AnswerA PublicKeyA StateA schemeA AdmissibleA verifyA)
open EthLib.Cryptography.Hash.Keccak (Lanes4)
open ThresholdLeanXmss.Tprf
open Tsig (Point Hash Keys OperatorSpec)

variable {C : Committee}

/-! ## The programs -/

/-- The top chain ends of the dealer are the top chain ends of the staged key generation, over each
hash and with the derivations `thresholdPrf`. -/
theorem chainEnds_eq {m : Type → Type} [Monad m] (hash : Hash C m) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (layer : Layer) (e : UInt32) :
    Tsig.chainEnds hash publicParam seeds layer e =
      LeanXmssStaged.chainEnds hash.lanes publicParam (Tsig.thresholdPrf hash seeds) layer e :=
  rfl

/-- At a selected chain point, the row entry of position 1 is `y₁ ⊕ f₁`, and the read of `f` with
the chain value `y₁` of `sign` gives `f₁`. Position 2 is the same. -/
theorem unmask_row (y₁ f₁ y₂ f₂ y₃ : Digest) :
    Tsig.unmask (Tsig.xor y₁ f₁, Tsig.xor y₂ f₂, y₃) ⟨1, by decide⟩ y₁ = f₁ ∧
      Tsig.unmask (Tsig.xor y₁ f₁, Tsig.xor y₂ f₂, y₃) ⟨2, by decide⟩ y₂ = f₂ := by
  cases y₁; cases f₁; cases y₂; cases f₂
  simp [Tsig.unmask, Tsig.xor]

/-- The read of `f` at position 0 is the chain value of `sign`. -/
theorem unmask_zero (row : Digest × Digest × Digest) (y : Digest) : Tsig.unmask row ⟨0, by decide⟩ y = y :=
  rfl

/-! ## Bad variants -/

/-- A `sign` at round 1 breaks `ExposureInvariant`. A log with only a round 1 has no operator
that can give the parts of a signature. -/
theorem signersAt_round1 (i : C.Party) (J : C.Quorum) (leafIndex : LeafIndex) (message : Message)
    (answer : Option Digest) :
    Tsig.signersAt (C := C) [⟨.round1 i J leafIndex message, answer⟩] leafIndex message = ∅ := by
  simp [Tsig.signersAt, Tsig.signerOf]

/-- A failed round 2 does not count. A round 2 with no answer gives no operator, also if it
evaluated the randomizer share. So the reduction must not make a `sign` for it. -/
theorem signersAt_failed_round2 (i : C.Party) (J : C.Quorum) (leafIndex : LeafIndex) (message : Message)
    (parts : C.Party → Digest) :
    Tsig.signersAt (C := C) [⟨.round2 i J leafIndex message parts, none⟩] leafIndex message = ∅ := by
  simp [Tsig.signersAt, Tsig.signerOf]

/-- A corruption counts at each leaf index, and a successful round 2 counts at its leaf index. -/
theorem signersAt_corrupt_round2 (i j : C.Party) (J : C.Quorum) (leafIndex : LeafIndex) (message : Message)
    (parts : C.Party → Digest) (keys : Keys C) (values : Vector (Option Digest) V) :
    Tsig.signersAt (C := C) [⟨.round2 i J leafIndex message parts, some values⟩, ⟨.corrupt j, some keys⟩]
      leafIndex message = {i, j} := by
  simp [Tsig.signersAt, Tsig.signerOf]

/-- A second `sign` at the final check breaks `AdmissibleInvariant`, also after a failed `sign`
and also for the same message. -/
theorem not_admissible_second_sign (leafIndex : LeafIndex) (message message' : Message)
    (answer answer' : Option AnswerA) :
    ¬AdmissibleA [⟨.sign leafIndex message, answer⟩, ⟨.sign leafIndex message', answer'⟩] := by
  simp [AdmissibleA, LeanXmssStaged.signedLeaf]

/-- One `tree`, one `opening`, one `find` and one `sign` at a leaf index keep the rule of use. -/
theorem admissible_one_of_each (b : Fin (2 ^ LAYER_HEIGHT)) (leafIndex : LeafIndex) (message : Message)
    (a₁ a₂ a₃ a₄ : Option AnswerA) :
    AdmissibleA [⟨.tree b, a₁⟩, ⟨.opening leafIndex message, a₂⟩, ⟨.find leafIndex message, a₃⟩,
      ⟨.sign leafIndex message, a₄⟩] := by
  simp [AdmissibleA, LeanXmssStaged.signedLeaf, List.filterMap_cons]

/-- A corruption answer with no `P` breaks `RealIdentity` and `IdealLeShadow`. The adversary
compares the answer with the public key, and the two differ if `P` is not zero. -/
theorem withParam_ne (keys : OperatorKeys C) {publicParam : PublicParam} (h : publicParam ≠ ⟨0, 0⟩) :
    keys.withParam ⟨0, 0⟩ ≠ keys.withParam publicParam := by
  intro heq
  exact h (congrArg Keys.publicParam heq).symm

/-- The corruption answer of the reduction has `P` of the staged public key. -/
theorem withParam_publicParam (keys : OperatorKeys C) (publicParam : PublicParam) :
    (keys.withParam publicParam).publicParam = publicParam :=
  rfl

/-- The alternative opening is the forgery. With an alternative opening, the reduction gives
it at message zero. -/
theorem outputR_alternative (forgery : Tsig.Forgery) (st : RState C) (leafIndex : LeafIndex) (seed : Digest)
    (h : st.alternative = some (leafIndex, seed)) :
    outputR (forgery, st) = ⟨⟨0, 0, 0, 0⟩, .opening leafIndex seed⟩ := by
  simp [outputR, h]

/-- The alternative opening is fresh. The one `opening` at its leaf index returned another seed,
so no request returned the forgery, also when the bound message is not zero. -/
theorem not_returned_alternative (leafIndex : LeafIndex) (message : Message) (seed other : Digest)
    (h : other ≠ seed) :
    ¬SufCma.Returned schemeA [⟨.opening leafIndex message, some (.opening leafIndex seed)⟩]
      ⟨⟨0, 0, 0, 0⟩, .opening leafIndex other⟩ := by
  rintro ⟨entry, hmem, -, hanswer⟩
  rw [List.mem_singleton] at hmem
  subst hmem
  simp only [Option.some.injEq, AnswerA.opening.injEq, true_and] at hanswer
  exact h hanswer.symm

/-- A wrong seed treated as a failure loses the win. A reduction that gives the seed of
`opening` itself does not win, because the request returned it. -/
theorem returned_genuine (leafIndex : LeafIndex) (message : Message) (seed : Digest) :
    SufCma.Returned schemeA [⟨.opening leafIndex message, some (.opening leafIndex seed)⟩]
      ⟨⟨0, 0, 0, 0⟩, .opening leafIndex seed⟩ :=
  ⟨_, List.mem_singleton_self _, rfl, rfl⟩

/-- A round 2 with no commitment check breaks `AlternativeWins`. The staged game accepts an
opening only if its commitment is the commitment of the public key. So a combined seed that the
operators did not check is no forgery. -/
theorem verifyA_opening (H : Array UInt64 → Id Lanes4) (pk : PublicKeyA) (leafIndex : LeafIndex) (seed : Digest) :
    verifyA H pk ⟨0, 0, 0, 0⟩ (.opening leafIndex seed) = true ↔
      pk.commitments[leafIndex.toNat]? =
        some (LeanXmssStaged.commitment H pk.publicKey.publicParam leafIndex seed) := by
  show decide ((⟨0, 0, 0, 0⟩ : Message) = ⟨0, 0, 0, 0⟩ ∧ pk.commitments[leafIndex.toNat]? =
    some (LeanXmssStaged.commitment H pk.publicKey.publicParam leafIndex seed)) = true ↔ _
  simp

/-- The staged game accepts no `found` answer and no `tree` answer as a forgery. -/
theorem verifyA_found (H : Array UInt64 → Id Lanes4) (pk : PublicKeyA) (message : Message) (randomizer : Randomizer)
    (codeword : Vector (Fin CHAIN_LENGTH) V) : verifyA H pk message (.found randomizer codeword) = false :=
  rfl

/-- A signature that `sign` returned is no win. So the reduction must keep its one `sign` for a
leaf index where `t` operators can give the parts. -/
theorem returned_sign (leafIndex : LeafIndex) (message : Message) (signature : Signature) :
    SufCma.Returned schemeA [⟨.sign leafIndex message, some (.signature signature)⟩]
      ⟨message, .signature signature⟩ :=
  ⟨_, List.mem_singleton_self _, rfl, rfl⟩

/-! ## The arithmetic at the largest committee -/

/-- The slack of the simulation claim at the largest committee, `t = 16` and `n = 31`. -/
theorem hiddenKeys_largest : hiddenKeys ⟨16, by decide⟩ = 300541156 := by
  simp [hiddenKeys, Committee.n]
  decide

/-- The cap of the requests of the reduction. -/
theorem maxRequestsA_eq : LeanXmssStaged.maxRequestsA = 12884967424 := by
  simp [LeanXmssStaged.maxRequestsA, LAYER_HEIGHT, LOG_LIFETIME]

end ThresholdLeanXmss.Reduction
