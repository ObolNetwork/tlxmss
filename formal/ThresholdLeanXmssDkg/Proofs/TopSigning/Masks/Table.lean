module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Masks.Eager

/-! # The fixed tables as a hash with recorded byte calls -/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.TopMask

open ThresholdLeanXmss.Mpc

open EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.HashSig (HashOutput)
open ThresholdLeanXmss.Tprf (lowHalf)
open OracleComp

variable {I : Type}

/-- Swapping the same pair of message contexts twice restores the table. -/
private theorem swap_involutive (root : I → Digest) : Function.Involutive (swap root) := by
  intro f
  funext ⟨i,m⟩
  simp [swap]

/-- The shift keeps all high halves and is its own inverse. -/
private theorem shift_involutive (offset : I → Digest) : Function.Involutive (shift offset) := by
  intro f
  funext ⟨i,m⟩
  by_cases h : m = (⟨0,0,1,0⟩ : Message)
  · simp only [shift, h, ite_true]
    exact (padShift _).left_inv _
  · simp [shift, h]

/-- Swapping two message columns of a finite uniform table preserves its law. -/
theorem swapLaw [Fintype I] : SwapLaw I := fun root =>
  SampleableType.map_uniformSample_evalDistEq_of_bijective (swap_involutive root).bijective

/-- Adding a fixed mask by XOR to a uniform column preserves its law. -/
theorem shiftLaw [Fintype I] : ShiftLaw I := fun offset =>
  SampleableType.map_uniformSample_evalDistEq_of_bijective (shift_involutive offset).bijective

/-- Reading the simulated pad after both permutations gives the masked real part. -/
theorem shifted_pad (root offset : I → Digest) (f : Columns I) (i : I) :
    lowHalf (shift offset (swap root f) (i, ⟨0,0,1,0⟩)) =
      Tsig.xor (offset i) (lowHalf (f (i, rootMessage (root i)))) := by
  simp [shift, swap, lowHalf_padShift]

end ThresholdLeanXmss.Dkg.TreeGeneration.TopMask

namespace ThresholdLeanXmss.Dkg.TreeGeneration.TopMask

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashInput HashOutput)
open OracleComp OracleSpec
open TopParts
attribute [local instance] Classical.propDecidable
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} (D : Coalition C)

/-- A hidden oracle cell matched to a PRF or mask input. -/
abbrev Cell := {y : TopX C D // TopMatched D y}
/-- A pad index for an honest quorum operator before the last honest operator. -/
abbrev Slot := {a : CellPadIndex C // a.2.2.2 ∈ (honestSigners D a.2.1).dropLast}

/-- The last honest operator of the quorum in operator order. -/
def last (J : C.Quorum) := (honestSigners D J).getLast (honestSigners_ne_nil D J)

/-- The list of honest quorum operators has the specified last operator. -/
theorem last_eq (J : C.Quorum) : (honestSigners D J).getLast? = some (last D J) :=
  List.getLast?_eq_some_getLast _

/-- The operator of a pad slot differs from the last honest quorum operator. -/
theorem slot_ne (a : Slot D) : a.val.2.2.2 ≠ last D a.val.2.1 :=
  ne_last_of_mem_dropLast (honestSigners_nodup D _) (last_eq D _) a.property

/-- The pair of the pad slot's operator and the last honest quorum operator. -/
def pair (a : Slot D) : C.Pair := C.pairOf a.val.2.2.2 (last D a.val.2.1) (slot_ne D a)

/-- The coalition lacks the pair key because both operators are honest. -/
theorem pair_hidden (a : Slot D) : Hidden D (.pair (pair D a)) := by
  have hi := List.dropLast_subset _ a.property
  have hl := List.mem_of_getLast? (last_eq D a.val.2.1)
  simp only [honestSigners, List.mem_filter, decide_eq_true_eq] at hi hl
  exact (hidden_pairOf D (slot_ne D a) hi.2.2).2 hl.2.2

/-- The hidden cell indexed by the operator, quorum, point, and message. -/
def column (sm : Slot D × Message) : Cell D :=
  let a := sm.1
  ⟨(⟨.pair (pair D a), pair_hidden D a⟩,
     .inr (padPoint a.val.1 a.val.2.2.1, sm.2, a.val.2.1)), trivial⟩

private theorem padPoint_inj {b b' : Fin (2 ^ LAYER_HEIGHT)} {c c' : Option (Fin V × Fin CHAIN_LENGTH)}
    (h : padPoint b c = padPoint b' c') : b = b' ∧ c = c' := by
  have hc : c = c' := by rw [← pointCell_padPoint b c, h, pointCell_padPoint]
  subst hc
  refine ⟨?_, rfl⟩
  rcases c with _ | ⟨l,mu⟩ <;> simp only [padPoint, Tsig.Point.chain.injEq, Tsig.Point.randomizer.injEq] at h <;>
    exact topKey_injective (by simpa [topKey] using h)

private theorem column_injective : Function.Injective (column D) := by
  rintro ⟨⟨⟨b,J,c,i⟩, hi⟩,m⟩ ⟨⟨⟨b',J',c',i'⟩,hi'⟩,m'⟩ h
  have e := congrArg (fun y : Cell D => (y.1.1.1, y.1.2)) h
  simp only [column, Prod.mk.injEq, KeyName.pair.injEq, Sum.inr.injEq] at e
  obtain ⟨hp,hx,rfl,rfl⟩ := e
  obtain ⟨rfl,rfl⟩ := padPoint_inj hx
  have he : i = i' := pairOf_left_injective _ _ hp
  subst he
  rfl

/-- The fixed answers at cells outside the mask columns. -/
abbrev Outside := {y : Cell D // y ∉ Set.range (column D)} → HashOutput

/-- The full table from its columns and the remaining cells. -/
def assemble (outside : Outside D) (f : Columns (Slot D)) (y : Cell D) : HashOutput :=
  if h : y ∈ Set.range (column D) then f h.choose else outside ⟨y,h⟩

/-- The assembled table reads a mask cell from its column. -/
theorem assemble_column (outside : Outside D) (f : Columns (Slot D)) (sm : Slot D × Message) :
    assemble D outside f (column D sm) = f sm := by
  have h : column D sm ∈ Set.range (column D) := ⟨_,rfl⟩
  simp only [assemble, h, dite_true, column_injective D h.choose_spec]

/-- The assembled table reads other cells from the outside answers. -/
theorem assemble_other (outside : Outside D) (f : Columns (Slot D)) {y : Cell D}
    (h : y ∉ Set.range (column D)) : assemble D outside f y = outside ⟨y,h⟩ := by
  simp [assemble,h]

/-- Independent uniform draws for the columns and the other cells give a uniform table. -/
theorem assemble_uniform :
    (do let outside ← $ᵗ (Outside D); let f ← $ᵗ (Columns (Slot D)); pure (assemble D outside f)) =ᵈ
      ($ᵗ (Cell D → HashOutput) : ProbComp _) := by
  apply SampleableType.evalDistEq_uniformSample_pair_of_bijective
  apply Function.bijective_iff_has_inverse.2
  refine ⟨fun g => (fun y => g y.val, g ∘ column D), ?_, ?_⟩
  · rintro ⟨outside,f⟩
    exact Prod.ext (funext fun y => assemble_other D outside f y.2) (funext (assemble_column D outside f))
  · intro g
    funext y
    by_cases h : y ∈ Set.range (column D)
    · obtain ⟨z,rfl⟩ := h
      exact assemble_column D _ _ z
    · exact assemble_other D _ _ h

end ThresholdLeanXmss.Dkg.TreeGeneration.TopMask

namespace ThresholdLeanXmss.Dkg.TreeGeneration.TopMask

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.Hash.Keccak (lanesBytes)
open OracleComp OracleSpec
open ThresholdLeanXmss.Tprf (lowHalf)
open ThresholdLeanXmss.Reduction.MapMonad (mapHash)
attribute [local instance] Classical.propDecidable
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

/-- The oracle for coins and recorded byte calls. -/
abbrev Recorded := DeriveOverSpec Unit

/-- Read a fixed byte answer and record its input if the call is charged. -/
def byteRead (Dset : Set HashInput) (bytes : HashInput → HashOutput) (b : HashInput) :
    OracleComp Recorded HashOutput :=
  if b ∈ Dset then do
    let _ ← (query (spec := Recorded) (.inr (.inl b)) : OracleComp Recorded HashOutput)
    pure (bytes b)
  else pure (bytes b)

/-- Keep each charged byte query as a log entry. Its answer is fixed by the byte table. -/
def record {X : Type} (Dset : Set HashInput) (bytes : HashInput → HashOutput) (f : X → HashOutput) :
    QueryImpl (DeriveSpec X) (OracleComp Recorded)
  | .inl (.inl n) => query (spec := Recorded) (.inl n)
  | .inl (.inr b) => byteRead Dset bytes b
  | .inr x => pure (f x)

/-- The handler that forwards coins and appends recorded byte inputs to the log. -/
def logImpl : QueryImpl Recorded (StateT (List HashInput) ProbComp)
  | .inl n => StateT.mk fun log => (fun r => (r,log)) <$> (unifSpec.query n : ProbComp _)
  | .inr (.inl b) => StateT.mk fun log => pure ((0 : HashOutput), log ++ [b])
  | .inr (.inr _) => pure (0 : HashOutput)

/-- Logging the marked calls gives the same result and log as direct fixed-table evaluation. -/
theorem record_eval {X α : Type} (Dset : Set HashInput) (bytes : HashInput → HashOutput)
    (f : X → HashOutput) (oa : OracleComp (DeriveSpec X) α) :
    simulateQ logImpl (simulateQ (record Dset bytes f) oa) = simulateQ (fixedImpl Dset bytes f) oa := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro ((n | b) | x)
  · simp [record,logImpl,fixedImpl]
  · by_cases h : b ∈ Dset <;> apply StateT.ext <;> intro log <;>
      simp [record,byteRead,h,logImpl,fixedImpl]
  · simp [record,fixedImpl]

variable {C : Committee} (D : Coalition C)

/-- The tables and the names used for an eager run. -/
structure Tables where
  u : {n : KeyName C // Hidden D n} → Seed
  enc : TopX C D → HashInput
  bytes : HashInput → HashOutput
  charged : Set HashInput

variable {D} (E : Tables D) (f : Cell D → HashOutput)

/-- The handler that restricts named calls to matched cells and records charged byte inputs. -/
def lower : QueryImpl (DeriveOverSpec (TopX C D)) (OracleComp Recorded) :=
  record E.charged E.bytes f ∘ₛ deriveRestrictImpl E.enc (TopMatched D) ∘ₛ deriveOverImpl

/-- **The recorded hash** reads fixed answers and records charged byte calls. -/
def markedHash := Mpc.mapHash (simulateQ (lower E f)) (namedOver D E.u)

/-- **The fixed hash** reads the same byte and cell tables without a log. -/
def valueHash : Tsig.Hash C Id where
  lanes a := HashSig.ofOutputLanes (E.bytes (lanesBytes a))
  prf seed x := lowHalf ((prfCell D E.u E.enc seed x).elim E.bytes f)
  mask key x m J := lowHalf ((maskCell D E.u E.enc key x m J).elim E.bytes f)

/-- Read the low half of a byte answer or a matched cell and record any charged byte input. -/
def readCell : HashInput ⊕ Cell D → OracleComp Recorded Digest
  | .inl b => lowHalf <$> byteRead E.charged E.bytes b
  | .inr y => pure (lowHalf (f y))

/-- The recorded PRF reads the cell for its seed and point. -/
theorem marked_prf (seed : Seed) (x : Tsig.Point) :
    (markedHash E f).prf seed x = readCell E f (prfCell D E.u E.enc seed x) := by
  simp only [markedHash, Mpc.mapHash, lower, QueryImpl.simulateQ_compose, namedOver_prf_restrict]
  cases prfCell D E.u E.enc seed x <;> simp [readCell,cellCall,record]

/-- The recorded mask reads the cell for its pair key, point, message and quorum. -/
theorem marked_mask (key : Seed) (x : Tsig.Point) (m : Message) (J : C.Quorum) :
    (markedHash E f).mask key x m J = readCell E f (maskCell D E.u E.enc key x m J) := by
  simp only [markedHash, Mpc.mapHash, lower, QueryImpl.simulateQ_compose, namedOver_mask_restrict]
  cases maskCell D E.u E.enc key x m J <;> simp [readCell,cellCall,record]

/-- The recorded lane hash reads the encoded lanes from the fixed byte table. -/
theorem marked_lanes (a : Array UInt64) :
    (markedHash E f).lanes a = HashSig.ofOutputLanes <$> byteRead E.charged E.bytes (lanesBytes a) := by
  have h : (namedOver D E.u).lanes a = HashSig.ofOutputLanes <$>
      (query (spec := DeriveOverSpec (TopX C D)) (.inr (.inl (lanesBytes a))) : OracleComp _ _) := by
    rw [← named_byte_eq]
    simp only [namedOver, namedTsig, Mpc.mapHash, Reduction.MapMonad.mapHash, Tsig.romHash,
      Tsig.Hash.ofBytes, HashSig.queryLanes, HashSig.oracleHash, simulateQ_map]
    rfl
  change simulateQ (lower E f) ((namedOver D E.u).lanes a) = _
  rw [h,simulateQ_map]
  simp [lower, deriveOverImpl, deriveRestrictImpl, record]

/-- The deterministic answer of a hash operation on fixed tables is its only possible answer,
including when the operation records its byte input. -/
def Answers {α : Type} (oa : OracleComp Recorded α) (a : α) : Prop := ∀ r ∈ support oa, r = a

/-- Recording a byte call preserves its fixed answer. -/
theorem answers_byte (b : HashInput) : Answers (byteRead E.charged E.bytes b) (E.bytes b) := by
  intro r hr
  by_cases h : b ∈ E.charged <;> simpa [byteRead,h] using hr

end ThresholdLeanXmss.Dkg.TreeGeneration.TopMask
