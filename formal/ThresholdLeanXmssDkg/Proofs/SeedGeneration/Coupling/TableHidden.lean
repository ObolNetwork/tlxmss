module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.TableEarly
public import VCVio.OracleComp.QueryTracking.RandomOracle.HiddenSeed

/-!
# Honest commitments in the hidden-seed game

Encode honest commitment queries as derivations at inputs fixed by the operator parts. The
hidden-seed bound charges a public hit on one of those inputs.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E : Type}

/-- **Honest commitment pair** consisting of an honest sender and any receiver. -/
abbrev HonestPair (D : Coalition C) := {p : C.Party × C.Party // p.1 ∉ D.1}

/-- **The honest commitments as derivations**. Under the fresh parts, the derivation of an
honest pair reads the setup table at the commit input of its sender to its receiver. -/
def commitEncoding (hn : C.n ≤ 256) (D : Coalition C) :
    SecretEncoding HashSpec (C.Party → Parts C) (HonestPair D) HashOutput where
  enc parts p := commitBytes .seedGen p.1.1 p.1.2 (revealTo .seedGen (parts p.1.1) p.1.1 p.1.2)
  range_eq _ _ := rfl
  injective _ p p' h := by
    obtain ⟨hi, hj⟩ := partyByte_eq_of_commitBytes_eq h
    exact Subtype.ext (Prod.ext (partyByte_injective hn hi) (partyByte_injective hn hj))

section Encoded

variable (aes : Aes) (circuits : RowCircuits) (settings : Settings) (ceremonies : ℕ)

/-- **The setup prefix as a hidden-seed program**. A program `oa` with no read of the fresh
parts gives the law of the parts, the log and the messages of `setupPrefix` in the real
game of `commitEncoding`. In the ideal game its log has at most `q` entries and holds each
cached public input. -/
def SetupPrefixEncoded (hn : C.n ≤ 256) : Prop :=
  ∀ (D : Coalition C) (A : DkgForger HashSpec C E) (q : ℕ),
    DkgForgerHashBounded circuits settings ceremonies A q → ∀ cache : HashSpec.QueryCache,
      ∃ oa : OracleComp (HashSpec.withDerivations (HonestPair D) HashOutput)
          (List (HashInput × HashOutput) × (C.Party → C.Party → Option (Msg E))),
        (∀ P : (C.Party → Parts C) → List (HashInput × HashOutput) →
            (C.Party → C.Party → Option (Msg E)) → Prop,
          Pr{let z ← (simulateQ HashSpec.romImpl
              ((setupPrefix aes D (liftNet A.net)).run' ⟨∅, ∅, ∅, [], []⟩)).run' cache}[
              P z.1 z.2.2.log z.2.1.2.2] =
            Pr{let own ← allParts (C := C)
               let z ← (simulateQ ((commitEncoding hn D).realImpl own) oa).run ∅}[
              P own z.1.1 z.1.2]) ∧
        ∀ z ∈ support ((simulateQ (SecretEncoding.idealImpl HashSpec (HonestPair D) HashOutput)
            oa).run (∅, ∅)),
          z.1.1.length ≤ q ∧ ∀ x : HashInput, (z.2.1 x).isSome → ∃ e ∈ z.1.1, e.1 = x

/-- The ideal game's log and messages give the independent view distribution. A public hit on
an encoded input gives a logged call at an honest commitment. -/
theorem setupViewsHidden_of_encoded (hn : C.n ≤ 256)
    (h : SetupPrefixEncoded aes circuits settings ceremonies hn (C := C) (E := E)) :
    SetupViewsHidden aes circuits settings ceremonies (C := C) (E := E) := by
  intro D A q hq cache
  obtain ⟨oa, heq, hideal⟩ := h D A q hq cache
  let ideal := (simulateQ (SecretEncoding.idealImpl HashSpec (HonestPair D) HashOutput) oa).run
    (∅, ∅)
  refine ⟨(fun z => z.1) <$> ideal, fun y hy => ?_, fun P => ?_⟩
  · rw [support_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact (hideal z hz).1
  rw [heq P]
  have hengine := (commitEncoding hn D).prEvent_bind_realImpl_le_or (ms := allParts (C := C)) oa
    fun own z => P own z.1.1 z.1.2
  refine hengine.trans ?_
  rw [prEvent_bind_map_swap, bind_map_left]
  refine prEvent_bind_mono_of_support _ _ _ fun z hz => prEvent_mono _ _ _ fun own hP => ?_
  rcases hP with hP | ⟨x, hx⟩
  · exact .inl hP
  · obtain ⟨e, he, hex⟩ := (hideal z hz).2 _ hx
    exact .inr ⟨e, he, x.1.1, x.1.2, x.2, hex⟩

end Encoded

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing
