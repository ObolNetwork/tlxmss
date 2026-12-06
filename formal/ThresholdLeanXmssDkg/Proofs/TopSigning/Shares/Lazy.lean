module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Shares.Sim

/-!
# Pads as lazy mask cells

In Game 2 of the proof of PRAWNS Theorem 5.1, each honest operator before the last uses the mask
shared with the last honest operator as its pad.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration.TopParts

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee}

section Lazy

variable {ι : Type} {hs : OracleSpec ι} (hash : Tsig.Hash C (OracleComp (unifSpec + hs)))
  (D : Coalition C) (forgerHash : QueryImpl (unifSpec + HashSpec) (OracleComp (unifSpec + hs)))

/-- **A lazy signing part** takes each pad from the mask cell shared with the last honest quorum
operator, at the pad message for that point and quorum. -/
def lazyPart (st : Tsig.SignerState C) (i : C.Party) (J : C.Quorum) (b : Fin (2 ^ LAYER_HEIGHT))
    (tree : Tsig.BottomTree) (x : Tsig.Point) : OracleComp (unifSpec + hs) Digest :=
  match (honestSigners D J).getLast? with
  | some last =>
      if i = last then do
        let value ← dealerTarget hash st b tree x
        let known ← coalitionParts hash D (coalitionKeys D st.dealer) J tree.root x
        let pads ← (honestSigners D J).dropLast.mapM fun j =>
          hash.mask ((st.dealer.keys j).pairKey last) x ⟨0, 0, 1, 0⟩ J
        pure ((known ++ pads).foldl Tsig.xor value)
      else hash.mask ((st.dealer.keys i).pairKey last) x ⟨0, 0, 1, 0⟩ J
  | none => pure ⟨0, 0⟩

/-- `simCallBody` with the parts `lazyPart`. -/
def lazyCallBody (B : TopForger HashSpec C) :=
  flagCallBodyOver hash D forgerHash
    (fun dealer => do
      let top ← dealerTree hash dealer.publicParam dealer.seeds .top
      let pads ← (samplePads : OracleComp (unifSpec + hs) (CellPadIndex C → Digest))
      pure (top, pads))
    (fun _ => topFlagAnswerOver hash D (lazyPart hash D) (realTopSearch hash)) B

end Lazy

variable (D : Coalition C) (Th : HashInput → HashOutput)

/-- **Equality of eager and lazy pads** requires the quorum to fit the encoding. From the
initial ideal state, reading pads from the pair mask cells gives the same win and log law as
sampling the pads. -/
def PadsLazyLaw : Prop :=
  C.n ≤ 32 → ∀ (B : TopForger HashSpec C) (publicParam : BitVec 128) (w v : SeedPriv C)
    (u : {n : KeyName C // Hidden D n} → Seed), TopPlaceholders D w u → TopGood D w v →
    (fun z => (z.1.2.1, z.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w))
        (simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl
          (simCallBody (namedOver D u) D forgerOver B publicParam
            (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair)))).run
        ⟨baseCache Th, ∅, []⟩ =ᵈ
      (fun z => (z.1.2.1, z.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w))
        (simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl
          (lazyCallBody (namedOver D u) D forgerOver B publicParam
            (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair)))).run
        ⟨baseCache Th, ∅, []⟩

/-- **The real parts are the lazy mask cells.** Within the quorum encoding limit, in the ideal
world from the start state, the flag body with the real parts of `Eval'` and the flag body with
`lazyPart` give one law of the win and of the log. This is the one-time pad of PRAWNS, proof of
Theorem 5.1, Game 2. -/
def MaskPadsLaw : Prop :=
  C.n ≤ 32 → ∀ (B : TopForger HashSpec C) (publicParam : BitVec 128) (w v : SeedPriv C)
    (u : {n : KeyName C // Hidden D n} → Seed), TopPlaceholders D w u → TopGood D w v →
    (fun z => (z.1.2.1, z.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w))
        (simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl
          (realCallBody (namedOver D u) D forgerOver B publicParam
            (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair)))).run
        ⟨baseCache Th, ∅, []⟩ =ᵈ
      (fun z => (z.1.2.1, z.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w))
        (simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl
          (lazyCallBody (namedOver D u) D forgerOver B publicParam
            (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair)))).run
        ⟨baseCache Th, ∅, []⟩

variable {D Th}

/-- `SimPartsLaw` from the two steps. -/
theorem simPartsLaw_of_lazy (hlazy : PadsLazyLaw D Th) (hmask : MaskPadsLaw D Th) : SimPartsLaw D Th :=
  fun hn B publicParam w v u hu hg =>
    (hmask hn B publicParam w v u hu hg).trans (hlazy hn B publicParam w v u hu hg).symm

end ThresholdLeanXmss.Dkg.TreeGeneration.TopParts
