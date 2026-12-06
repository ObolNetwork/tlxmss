module

public import ThresholdLeanXmssDkg.Proofs.ReductionBudget.ForwardedCalls

/-!
# Forwarded calls inside a batch

Input sharing charges the PRF points.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec PFunctor.FreeM

attribute [local instance] Classical.propDecidable
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {E P : Type} [Field E] [Algebra Bit E]
variable (K : Constants C E) (aes : Aes) (D : Coalition C) (mode : ReshareMode)
/-- The ceremony hash that uses hidden streams for keys outside the coalition. -/
abbrev hiddenCeremonyHash := hiddenHash (romHash C aes) D

omit [Field E] [Algebra Bit E] in
/-- The cost on the local queries of an operator is the indicator used in its structural budget. -/
private theorem partyCharge_eq :
    partyCharge (E := E) (C := C) (indicator (WorldCounted (hs := HashSpec) (C := C) (Forwarded C))) =
      fun t => ((if PartyCounted (E := E) (hs := HashSpec) (C := C) (Forwarded C) t then 1 else 0 : ℕ) : ℕ∞) := by
  funext t
  rcases t with (q | out) | g
  · by_cases h : WorldCounted (hs := HashSpec) (C := C) (Forwarded C) q <;>
      simp [partyCharge, partyCost, AnySpec.PartyCounted, indicator, h]
  · simp [partyCharge, partyCost, AnySpec.PartyCounted]
  · exact g.elim

omit [Field E] [Algebra Bit E] in
private theorem fromPartyCost {α : Type} {oa : PartyM (StreamWorld HashSpec C) C E RealSpec α}
    {n : ℕ} (h : PartyCost (WorldCounted (hs := HashSpec) (Forwarded C)) oa n) :
    IsQueryBoundP oa.run (PartyCounted (hs := HashSpec) (E := E) (Forwarded C)) n := by
  apply (isQueryBoundP_iff_cost_le _ _ _).2
  rwa [PartyCost, partyCharge_eq] at h

private theorem elemFree : CodecFree (Forwarded C) (elementCodec (hiddenCeremonyHash aes D) K) :=
  ThresholdLeanXmss.Dkg.elementCodec_cost (hashCost aes D) K

omit [Field E] [Algebra Bit E] in
private theorem bitFree : CodecFree (Forwarded C) (bitCodec (E := E) (hiddenCeremonyHash aes D)) :=
  ThresholdLeanXmss.Dkg.bitCodec_cost (hashCost aes D)

private theorem openRepFree (ctx : Context C) (v : Shares C Bit) (count : ℕ) :
    IsQueryBoundP (openRepHeld (hiddenHash (romHash C aes) D) K ctx v count).run
      (PartyCounted (hs := HashSpec) (C := C) (E := E) (Forwarded C)) 0 := by
  have digests : ∀ (c : C.Term → Prop) [DecidablePred c] (y z : C.Term →
      OracleComp (unifSpec + StreamWorld HashSpec C) Seed),
      (∀ T, IsQueryBoundP (y T) (WorldCounted (hs := HashSpec) (C := C) (Forwarded C)) 0) →
      (∀ T, IsQueryBoundP (z T) (WorldCounted (hs := HashSpec) (C := C) (Forwarded C)) 0) →
      IsQueryBoundP (C.terms.mapM fun T => if c T then y T else z T)
        (WorldCounted (hs := HashSpec) (C := C) (Forwarded C)) 0 :=
    fun c _ y z hy hz => Mpc.isQueryBoundP_mapM_zero _ (fun T => by
      split_ifs
      · exact hy T
      · exact hz T) _
  have copies := fun (y : C.Term → List Bit) T => (hashCost aes D).copy (y T)
  have pures := fun (_ : C.Term) => (isQueryBoundP_pure _ _ _ : IsQueryBoundP
    (pure zeroSeed : OracleComp (unifSpec + StreamWorld HashSpec C) Seed)
    (WorldCounted (hs := HashSpec) (C := C) (Forwarded C)) 0)
  unfold openRepHeld
  refine optionT_bind_bound (n := 0) (m := 0)
    (localStep_bound (digests _ _ _ (copies _) pures)) (fun _ => ?_) (by omega)
  refine optionT_bind_bound (n := 0) (m := 0) (exchange_bound _) (fun _ => ?_) (by omega)
  dsimp only
  refine optionT_bind_bound (n := 0) (m := 0) (localStep_bound (digests _ _ _ pures (copies _)))
    (fun _ => ?_) (by omega)
  exact optionT_bind_bound (require_bound _) (fun _ => isQueryBoundP_pure _ _ 0) le_rfl

private theorem openFree (em : Option (Emulation C)) (store : List (List Bit) → P → P) :
    ExecBound (Forwarded C) ((Instr.open store : Instr P).exec (hiddenHash (romHash C aes) D) K
      mode em) 0 := by
  simp only [Instr.exec]
  exact (execBound_bind execBound_get fun s => execBound_bind (execBound_party
    (openRepFree K aes D _ _ _)) fun _ => execBound_set _).mono (by simp)

/-- The charges of a batch are zero except at its inputs. The final public step is charged separately. -/
theorem batchStep_bound (em : Option (Emulation C)) (i : Instr P) (h : ∀ f, i ≠ .public f) :
    ExecBound (Forwarded C) (i.exec (hiddenCeremonyHash aes D) K mode em)
      (match i with | .input b _ => b.points.length * C.terms.length | _ => 0) := by
  cases i with
  | input b f =>
    simp only [Instr.exec]
    exact (execBound_bind execBound_get fun s =>
      execBound_bind (execBound_party (fromPartyCost (inputShares_cost (hashCost aes D) s.ctx _)))
        fun _ => execBound_set _).mono (by simp)
  | and => exact and_copyFree (P := P) K aes D mode (bitFree aes D)
  | out => exact out_execBound _ K mode em
  | rerand => exact rerand_copyFree (P := P) K aes D mode (bitFree aes D)
  | check => exact check_copyFree (P := P) K aes D mode (elemFree K aes D)
  | «open» store => exact openFree K aes D mode em store
  | «public» f => exact (h f rfl).elim

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount
