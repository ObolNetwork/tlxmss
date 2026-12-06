module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Shares.Frame

/-!
# Eager sampling and the one-time pad

In Game 2 of the proof of PRAWNS Theorem 5.1, the pad for an honest pair masks its part.
Exchanging the pad and root cells preserves their joint distribution.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.TopMask

open ThresholdLeanXmss.Mpc

open EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec
open ThresholdLeanXmss.Tprf (lowHalf)

attribute [local instance] Classical.propDecidable

/-- The finite set covers all byte queries, including branches chosen after a private draw. -/
def Covered {X α : Type} (S : Finset HashInput) (oa : OracleComp (DeriveSpec X) α) : Prop :=
  AllQueriesSatisfy oa fun t => match t with
    | .inl (.inr b) => b ∈ S
    | _ => True

/-- Byte and hidden answers are fixed. Coins stay fresh and byte queries keep their original log. -/
def fixedImpl {X : Type} (Dset : Set HashInput) (bytes : HashInput → HashOutput)
    (cells : X → HashOutput) : QueryImpl (DeriveSpec X) (StateT (List HashInput) ProbComp) := fun t =>
  match t with
  | .inl (.inl n) => StateT.mk fun log => (fun r => (r, log)) <$> (unifSpec.query n : ProbComp _)
  | .inl (.inr b) => StateT.mk fun log => pure (bytes b, if b ∈ Dset then log ++ [b] else log)
  | .inr x => pure (cells x)

/-- Fill the reachable byte inputs, retaining every value already cached. -/
def fillBytes (S : Finset HashInput) (c : HashSpec.QueryCache) (f : S → HashOutput) (b : HashInput) :
    HashOutput := (c b).getD (if h : b ∈ S then f ⟨b,h⟩ else 0)

/-- Fill the hidden table, retaining every value already cached. -/
def fillCells {X : Type} (c : (X →ₒ HashOutput).QueryCache) (f : X → HashOutput) (x : X) :
    HashOutput := (c x).getD (f x)

/-- **The eager law** preserves the joint output and ordered byte log from any initial caches. -/
def EagerLaw (X : Type) [DecidableEq X] [Fintype X] : Prop :=
  ∀ {α : Type} (Dset : Set HashInput) (S : Finset HashInput) (oa : OracleComp (DeriveSpec X) α),
    Covered S oa → ∀ s : DeriveState X,
      (fun z => (z.1, z.2.log)) <$> (simulateQ (deriveIdealImpl Dset) oa).run s =ᵈ
        ($ᵗ (S → HashOutput) >>= fun g => $ᵗ (X → HashOutput) >>= fun f =>
          (simulateQ (fixedImpl Dset (fillBytes S s.cache g) (fillCells s.table f)) oa).run s.log)

/-- One column for each non-last honest operator, with a cell for each evaluation context. -/
abbrev Columns (I : Type) := I × Message → HashOutput

/-- Exchange the root and pad contexts in each column. -/
def swap {I : Type} (root : I → Digest) (f : Columns I) : Columns I := fun (i,m) =>
  f (i, Equiv.swap (⟨0,0,1,0⟩ : Message) (rootMessage (root i)) m)

/-- Shift the low half of the pad cell of each column by the rest of its operator's part. -/
def shift {I : Type} (offset : I → Digest) (f : Columns I) : Columns I := fun (i,m) =>
  if m = (⟨0,0,1,0⟩ : Message) then padShift (offset i) (f (i,m)) else f (i,m)

/-- **The swap law** preserves the uniform column table for every fixed choice of roots. -/
def SwapLaw (I : Type) [Fintype I] : Prop :=
  ∀ (root : I → Digest), swap root <$> ($ᵗ (Columns I) : ProbComp _) =ᵈ ($ᵗ (Columns I))

/-- **The shift law** preserves the uniform column table after fixing the other contributions. -/
def ShiftLaw (I : Type) [Fintype I] : Prop :=
  ∀ (offset : I → Digest), shift offset <$> ($ᵗ (Columns I) : ProbComp _) =ᵈ ($ᵗ (Columns I))

end ThresholdLeanXmss.Dkg.TreeGeneration.TopMask
