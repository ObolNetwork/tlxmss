import ThresholdLeanXmssSecurity.Proof.SigningCompilerO1Coupled
import ThresholdLeanXmssSecurity.Proof.SigningCompilerO1Events
import ThresholdLeanXmssSecurity.Proof.SigningCompilerO1Runs
import ThresholdLeanXmssSecurity.Proof.SigningCompilerO1RealLog

/-! # The real event over fixed tables

- `realRun_mem_traceRun` states that each outcome of the real run over fixed tables is an outcome
  of the trace run.
- `realRun_flag` states that the flag of the result of the real run is the flag of its final state.
-/

open OracleComp OracleSpec HashSig LeanXmss ThresholdLeanXmss
open OracleComp.ProgramLogic.Relational
noncomputable section
namespace ThresholdLeanXmssSecurity.SigningCompilerO1Final
open SigningOpeningProof SigningSecurityProof SigningLaneHybridCapProof
open SigningLaneHybridCapO1Proof SigningCompilerCouplingProof
open SigningCompilerShare SigningCompilerShareTag SigningCompilerShareTables
open SigningCompilerRealTables SigningCompilerShareCap
open SigningCompilerSyncFrame SigningCompilerSyncReal SigningCompilerSyncStop
open SigningCompilerSyncRelease SigningCompilerSyncTreeControl SigningCompilerSyncTreeRows
open SigningCompilerO1SourceProof SigningCompilerO1Basics SigningCompilerUntil
open SigningCompilerO1Sync
open XmssSecurity.CappedChain
open SigningCompilerO1Tail SigningCompilerO1Events SigningCompilerO1Runs SigningCompilerO1Tables
variable {C : Committee}
attribute [local instance] Classical.propDecidable

section Share
variable (prims : Primitives) (A : TsigAdversary C) (x : Keys3 C) (q : ℕ) (s : HiddenKey → Digest)
  (pads : Point → Digest)

private theorem mem_uniform_bind {α β : Type} [SampleableType α] (f : α → ProbComp β)
    (a : α) (r : β) (h : r ∈ support (f a)) : r ∈ support (($ᵗ α) >>= f) :=
  (mem_support_bind_iff _ _ _).2 ⟨a, mem_support_uniformSample α, h⟩

private theorem mem_fixed_tables {S P U R N α : Type} [SampleableType S] [SampleableType P]
    [SampleableType U] [SampleableType R] [SampleableType N]
    (run : ProbComp α) (fixed : S → P → U → R → N → ProbComp α)
    (law : run =ᵈ (do
      let s ← $ᵗ S
      let p ← $ᵗ P
      let u ← $ᵗ U
      let r ← $ᵗ R
      let n ← $ᵗ N
      fixed s p u r n))
    (s : S) (p : P) (u : U) (r : R) (n : N) (z : α)
    (hz : z ∈ support (fixed s p u r n)) : z ∈ support run := by
  rw [OracleComp.support_eq_of_evalDistEq law]
  exact mem_uniform_bind _ s z (mem_uniform_bind _ p z (mem_uniform_bind _ u z
    (mem_uniform_bind _ r z (mem_uniform_bind _ n z hz))))

set_option linter.constructorNameAsVariable false in
/-- Each outcome of the real run over fixed tables is an outcome of the trace run. -/
theorem realRun_mem_traceRun (hkeys : ¬TprfSecurityProof.KeyCollision x.2.1 x.2.2)
    (u : C.Term × CPoint → HashOutput) (rest : RestSlot C → HashOutput)
    (noise : ChainNoiseIndex → HashOutput) (r : SigningLaneUnionProof.TraceOutcome C)
    (hr : r ∈ support (realRun prims A x s pads (gOf s pads u) rest noise)) :
    r ∈ support (SigningLaneUnionProof.traceRun prims A x) := by
  with_reducible
    exact mem_fixed_tables (SigningLaneUnionProof.traceRun prims A x)
      (fun ds ps us rs ns => realRun prims A x ds ps (gOf ds ps us) rs ns)
      (traceRun_eq_realRun prims A x hkeys) s pads u rest noise r hr

set_option maxRecDepth 100000 in
/-- The flag of the result of the real run over fixed tables is the flag of its final state. -/
theorem realRun_flag (hkeys : ¬TprfSecurityProof.KeyCollision x.2.1 x.2.2)
    (u : C.Term × CPoint → HashOutput) (rest : RestSlot C → HashOutput)
    (noise : ChainNoiseIndex → HashOutput) (r : SigningLaneUnionProof.TraceOutcome C)
    (hr : r ∈ support (realRun prims A x s pads (gOf s pads u) rest noise)) :
    r.1.1.1.2 = r.2.2.1.2 :=
  SigningCompilerO1RealLog.traceRun_flag prims x A r
    (realRun_mem_traceRun prims A x s pads hkeys u rest noise r hr)

end Share

end ThresholdLeanXmssSecurity.SigningCompilerO1Final

/-- info: 'ThresholdLeanXmssSecurity.SigningCompilerO1Final.realRun_mem_traceRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ThresholdLeanXmssSecurity.SigningCompilerO1Final.realRun_mem_traceRun

/-- info: 'ThresholdLeanXmssSecurity.SigningCompilerO1Final.realRun_flag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ThresholdLeanXmssSecurity.SigningCompilerO1Final.realRun_flag
