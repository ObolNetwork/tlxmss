module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedTerminalLeft
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedCouplingStateTargets

/-!
# The terminal check

`terminalValues` proves `TerminalValues (hopInduction C)`, and `terminalContract` proves
`TerminalContract (hopInduction C)` from it by `terminalContract_of_values`. Each value of the left
side is the value under a fixed oracle (`leftRun_fixed`). Its verification is the verification
under the answers, and its honest result is `cold` by `honestSignature_eq_cold`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.StagedCoupling.TerminalProof

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open LeanXmssStaged (PublicKeyA StateA IdealKey schemeA)
open ThresholdLeanXmss.Tprf ThresholdLeanXmss.Reduction.StagedCoupling.RunCommon

variable {C : Committee}

-- A hypothesis `z ∈ support prog` used as a term makes Lean unfold the whole program otherwise.
attribute [local irreducible] MonadAttach.support

/-- The signature of the staged signer is `cold` at the key, `P` and the top tree of the key
generation. The right side is a hash computation under the answers, and `coldReplay` gives this
with `KeyFamily`. -/
theorem sign_cold {answers : Answers} {w : StagedRun.World C} (hcache : w.cache.AgreesWithFn answers)
    {initial : StateA} (hfam : LeanXmssStaged.CappedChain.KeyFamily w.cache initial w.signer)
    (e : LeafIndex) (m : Message) :
    (evalWithAnswerFn answers (Internal.signWithTrials Unforgeability.H (w.signer.key.prf Unforgeability.H)
      w.signer.secretKey e m (hashTrials Unforgeability.H))).1 =
      evalWithAnswerFn answers
        (ReplayFacts.cold w.signer.key initial.secretKey.publicParam initial.secretKey.top e m) := by
  obtain ⟨next, hrun, hnext⟩ := answersRun_hash answers (Internal.signWithTrials Unforgeability.H
    (w.signer.key.prf Unforgeability.H) w.signer.secretKey e m (hashTrials Unforgeability.H)) w.cache hcache
  have hmem : (evalWithAnswerFn answers (Internal.signWithTrials Unforgeability.H (w.signer.key.prf Unforgeability.H)
      w.signer.secretKey e m (hashTrials Unforgeability.H)), next) ∈
        support (answersRun answers (liftM (Internal.signWithTrials Unforgeability.H (w.signer.key.prf Unforgeability.H)
          w.signer.secretKey e m (hashTrials Unforgeability.H)) : RomComp _) w.cache) := by
    rw [hrun]
    exact (mem_support_pure_iff _ _).2 rfl
  have hrom := (answersSupport answers _ _ w.cache hcache _ hmem).1
  have hro : (evalWithAnswerFn answers (Internal.signWithTrials Unforgeability.H (w.signer.key.prf Unforgeability.H)
      w.signer.secretKey e m (hashTrials Unforgeability.H)), next) ∈
        support ((simulateQ HashSpec.randomOracle (Internal.signWithTrials Unforgeability.H
          (w.signer.key.prf Unforgeability.H) w.signer.secretKey e m (hashTrials Unforgeability.H))).run w.cache) := by
    rw [← LeanXmssStaged.run_romImpl_liftM]
    exact hrom
  have hres := ReplayFacts.coldReplay w.signer.key w.signer.secretKey w.cache e m _ hfam.2.2.2 hro
  rw [hfam.2.1, hfam.2.2.1] at hres
  exact (hres.eval answers fun x a hx => hnext hx).symm

/-- With no stop, the verification and the honest result of the dealer of `D` on the left side are
the verification and the signature of the staged signer on the right side. The fixed-key
calculation `hfixed` gives the related key for each fixed hash with the PRF of the key. So the pads
that the left side samples do not change the honest result. -/
theorem terminalValues
    (hfixed : ∀ (a : Answers) (k : IdealKey) (pk : PublicKeyA) (i : StateA),
      KeygenUnder a k pk i →
      pk.publicKey.publicParam = k.publicParam ∧
      (∀ e : LeafIndex, pk.commitments[e.toNat]? =
        some (evalWithAnswerFn a
          (LeanXmssStaged.commitment Unforgeability.H k.publicParam e (k.seed .bottom e)))) ∧
      ∀ h : Tsig.Hash C Id,
        (∀ x, h.lanes x = evalWithAnswerFn a (Unforgeability.H x)) →
        Tsig.dealerPrf h (dealerOf pk) = k.prf h.lanes →
        Tsig.RelatedKey h (dealerOf pk) (ReplayFacts.coldKey i.secretKey)) :
    TerminalValues (hopInduction C) := by
  intro answers pk forgery s w hrel hstop
  obtain ⟨initial, hkg, hfam⟩ := hrel.inner.family
  obtain ⟨hP, -, hrelk⟩ := hfixed answers w.signer.key pk initial hkg
  refine relTriple_post_mono (relTriple_prod
    (P := fun x => x = (evalWithAnswerFn answers (verifyWith Unforgeability.H pk.publicKey forgery.message
      forgery.signature), (evalWithAnswerFn answers (ReplayFacts.cold w.signer.key initial.secretKey.publicParam
        initial.secretKey.top forgery.signature.leafIndex forgery.message)).toOption))
    (Q := fun y => y = (evalWithAnswerFn answers (verifyWith Unforgeability.H pk.publicKey forgery.message
      forgery.signature), (evalWithAnswerFn answers (ReplayFacts.cold w.signer.key initial.secretKey.publicParam
        initial.secretKey.top forgery.signature.leafIndex forgery.message)).toOption)) ?_ ?_)
    fun x y h => h.1.trans h.2.symm
  · intro z hz
    have hprog : (do
        let verified ← liftM (verifyWith (hashD C).lanes pk.publicKey forgery.message forgery.signature)
        let honest ← liftM (Tsig.honestSignature (hashD C) (dealerOf pk) forgery.signature.leafIndex forgery.message)
        pure (verified, honest) : MonitorM C (Bool × Option Signature)) = liftM (terminalD (C := C) pk forgery) := by
      simp only [terminalD, liftM_bind, liftM_pure]
    rw [hprog, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨table, hext, hval⟩ := leftRun_fixed answers _ (terminalD_blocked pk forgery) s hrel.shared.2 y hy
    rw [hval, terminalD_fixed]
    have hkey : table.key = w.signer.key := hext.1.trans hrel.shared.1.key
    have hprf := termHash_prf (C := C) answers table pk (hP.trans (congrArg IdealKey.publicParam hkey.symm))
    rw [hkey] at hprf
    rw [ReplayFacts.honestSignature_eq_cold (sk := initial.secretKey) (termHash_lanes answers table) hprf
      (hrelk _ (termHash_lanes answers table) hprf)]
  · intro y hy
    have hout : outputR (forgery, w.r) = ⟨forgery.message, .signature forgery.signature⟩ := by
      simp [outputR, hstop]
    obtain ⟨next, hrun, -⟩ := answersRun_hash answers (do
      let verified ← verifyWith Unforgeability.H pk.publicKey forgery.message forgery.signature
      let canonical ← Internal.signWithTrials Unforgeability.H (w.signer.key.prf Unforgeability.H)
        w.signer.secretKey forgery.signature.leafIndex forgery.message (hashTrials Unforgeability.H)
      pure (verified, canonical.1.toOption)) w.cache hrel.inner.agrees
    have hverify : schemeA.verify pk forgery.message (.signature forgery.signature) =
        liftM (verifyWith Unforgeability.H pk.publicKey forgery.message forgery.signature) := rfl
    simp only [liftM_bind, liftM_pure] at hrun
    simp only [rightCheck, hout, hverify, hrun, map_pure, support_pure, Set.mem_singleton_iff] at hy
    rw [hy]
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    rw [sign_cold hrel.inner.agrees hfam]

/-- The terminal contract at the invariant of the pending-query induction. -/
theorem terminalContract
    (hfixed : ∀ (a : Answers) (k : IdealKey) (pk : PublicKeyA) (i : StateA),
      KeygenUnder a k pk i →
      pk.publicKey.publicParam = k.publicParam ∧
      (∀ e : LeafIndex, pk.commitments[e.toNat]? =
        some (evalWithAnswerFn a
          (LeanXmssStaged.commitment Unforgeability.H k.publicParam e (k.seed .bottom e)))) ∧
      ∀ h : Tsig.Hash C Id,
        (∀ x, h.lanes x = evalWithAnswerFn a (Unforgeability.H x)) →
        Tsig.dealerPrf h (dealerOf pk) = k.prf h.lanes →
        Tsig.RelatedKey h (dealerOf pk) (ReplayFacts.coldKey i.secretKey)) :
    TerminalContract (hopInduction C) :=
  terminalContract_of_values (terminalValues hfixed)

end ThresholdLeanXmss.Reduction.StagedCoupling.TerminalProof
