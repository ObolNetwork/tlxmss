module

public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.LazyInvariant

/-!
# Hop 4 in two parts

`LazyHop` of `Hops.lean` splits at the lazy world with `f` sampled at the start.

- `CompletionHop` compares the eager table with `F = f` and the lazy completion, for the same `f`.
  `historyStep` gives its structural part.
- `LazyValueHop` compares `f` sampled at the start and `f` sampled at the first read.

`lazyHop_of_parts` proves `LazyHop` from the two parts.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Tprf

open OracleComp OracleSpec
open EthLib.Cryptography EthLib.Cryptography.Xmss
open Tsig (Point)

variable {C : Committee}

/-- The lazy world with `f` sampled at the start. A term slot still gets its value at its first
read. -/
def lazyWorldF (C : Committee) : TableWorld C :=
  { lazyWorld C with
    init := do
      let master ← (liftM (sampleMasterKey (C := C)) : RomComp _)
      let f ← (liftM ($ᵗ (Point → BitVec 128) : ProbComp _) : RomComp _)
      pure (⟨master, fun x => some (Tsig.lanes2 (f x)), fun _ => none, fun _ => none, [], []⟩ : LazyState C) }

/-- Hop 4, the completion. The eager table with `F = f` and the lazy completion agree before the
stop, with `f` sampled at the start in both worlds. -/
def CompletionHop (C : Committee) : Prop := (eagerWorld C true).world.AgreesBeforeStop (lazyWorldF C).world

/-- Hop 4, the value. `f` sampled at the start and `f` sampled at the first read agree before the
stop. -/
def LazyValueHop (C : Committee) : Prop := (lazyWorldF C).world.AgreesBeforeStop (lazyWorld C).world

/-- The two parts give hop 4. -/
theorem lazyHop_of_parts (hcompletion : CompletionHop C) (hvalue : LazyValueHop C) : LazyHop C :=
  hcompletion.trans hvalue

end ThresholdLeanXmss.Tprf
