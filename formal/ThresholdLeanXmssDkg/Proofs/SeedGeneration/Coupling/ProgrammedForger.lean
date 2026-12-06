module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.RealUnread

/-!
# The forger of the dealt game reads no coalition key

`dealtForger` puts the coalition keys of its input only into the field `corrupt` of its `Dealt`
values, and `forgerTopImpl` reads only the trees of these values (`Dealt.tree`, `data.bottom`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {E : Type}

private theorem coupleProgrammedDealtTree (corrupt corrupt' : C.Party → Option (Tsig.Keys C))
    (bottom : Fin (2 ^ LAYER_HEIGHT) → Option (Tsig.BottomTree × Digest)) (top : GenTree)
    (pads : PadIndex C → Digest) :
    Dealt.tree ⟨corrupt, bottom, top, pads⟩ = Dealt.tree ⟨corrupt', bottom, top, pads⟩ := by
  funext tree
  cases tree <;> rfl

variable [Field E] [Algebra Bit E]
variable (aes : Aes) (K : Constants C E) (circuits : RowCircuits) (settings : Settings)
  (ceremonies : ℕ)

private theorem coupleProgrammedForgerParties (D : Coalition C)
    (corrupt corrupt' : C.Party → Option (Tsig.Keys C))
    (bottom : Fin (2 ^ LAYER_HEIGHT) → Option (Tsig.BottomTree × Digest)) (top : GenTree)
    (pads : PadIndex C → Digest) (seeds : C.Term → Seed) (keys : C.Party → Option (Tsig.Keys C)) :
    forgerParties (byteWorld aes) D K circuits settings ⟨corrupt, bottom, top, pads⟩ seeds keys =
      forgerParties (byteWorld aes) D K circuits settings ⟨corrupt', bottom, top, pads⟩ seeds keys := by
  funext session tree
  unfold forgerParties
  rw [coupleProgrammedDealtTree corrupt corrupt']

private theorem coupleProgrammedForgerTopImpl (D : Coalition C) (A : DkgForger HashSpec C E)
    (corrupt corrupt' : C.Party → Option (Tsig.Keys C))
    (bottom : Fin (2 ^ LAYER_HEIGHT) → Option (Tsig.BottomTree × Digest)) (top : GenTree)
    (pads : PadIndex C → Digest) (seeds : C.Term → Seed) (keys : C.Party → Option (Tsig.Keys C)) :
    forgerTopImpl (byteWorld aes) D K circuits settings ceremonies ⟨corrupt, bottom, top, pads⟩
        seeds keys A =
      forgerTopImpl (byteWorld aes) D K circuits settings ceremonies ⟨corrupt', bottom, top, pads⟩
        seeds keys A := by
  funext t
  rcases t with t | ((tree | request | request) | request)
  · rfl
  · simp only [forgerTopImpl, forgerCeremonyRequest,
      coupleProgrammedForgerParties aes K circuits settings D corrupt corrupt', coupleProgrammedDealtTree corrupt corrupt']
  · rfl
  · rfl
  · rfl

private theorem coupleProgrammedDealtForger_main (D : Coalition C) (A : DkgForger HashSpec C E)
    (state : A.net.State) (keys : C.Party → Option (Tsig.Keys C)) (ok : Bool) (table : TableState C)
    (publicKey : PublicKey) (top : GenTree) (coalition coalition' : C.Party → Option (Tsig.Keys C)) :
    (dealtForger aes K circuits settings ceremonies D A state keys ok table).main
        ⟨publicKey, top, coalition⟩ =
      (dealtForger aes K circuits settings ceremonies D A state keys ok table).main
        ⟨publicKey, top, coalition'⟩ := by
  simp only [dealtForger, coupleProgrammedForgerTopImpl aes K circuits settings ceremonies D A coalition
    coalition']

/-- The main program of `dealtForger` reads no coalition key from its input. -/
theorem coupleProgrammedForgerIgnoresCorruptPairs :
    ForgerIgnoresCorruptPairs aes K circuits settings ceremonies := by
  intro D A state keys ok table dealer pairs _ publicKey top st rest cache
  rw [coupleProgrammedDealtForger_main aes K circuits settings ceremonies D A state keys ok table publicKey
    top (coalitionKeys D dealer) (coalitionKeys D { dealer with pairKeys := pairs })]

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing
