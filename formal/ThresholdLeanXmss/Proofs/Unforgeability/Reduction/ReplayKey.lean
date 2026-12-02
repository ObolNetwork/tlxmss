module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.ReplaySteps

/-!
# The link of the staged signer to its generated key

`KeyFamily cache initial signer` says that the staged signer has the ideal key, `P` and the top tree
of `initial`, and that the cache fixes its kept trees.

- `keyFamily_run`: each computation of `R` keeps it, also inside a callback.
- `keyObligations`: with the replay invariant, it meets the obligations of `keeps_handler`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.ReplayKey

open OracleComp OracleSpec DeterministicSigning
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open LeanXmssStaged (StateA RequestA PublicKeyA schemeA)
open LeanXmssStaged.CappedChain (KeyFamily)
open ThresholdLeanXmss.Tprf ThresholdLeanXmss.Reduction.StagedRun ThresholdLeanXmss.Reduction.ReplayFacts

variable {C : Committee}

-- A hypothesis `z ∈ support prog` used as a term makes Lean unfold the whole program otherwise.
attribute [local irreducible] MonadAttach.support

theorem keyFamily_lift (initial : StateA) {β : Type} (oa : OracleComp StagedSpec β) :
    Triple (fun w : StagedRun.World C => KeyFamily w.cache initial w.signer) (liftM oa : RM C β)
      fun _ w => KeyFamily w.cache initial w.signer := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      rw [liftM_pure]
      exact Triple.pure (post := fun _ w => KeyFamily w.cache initial w.signer) a
  | query_bind t k ih =>
      rw [liftM_bind]
      refine Triple.bind ?_ fun a => ih a
      rintro w ⟨hk, hp, ht, hc⟩ z hz
      have hle := (runW_mono _ w z hz).1
      rcases t with t | request
      · obtain ⟨c, -, h2⟩ := (mem_support_runW_query t w z).1 hz
        rw [h2] at hle ⊢
        exact ⟨hk, hp, ht, keptResolve_mono hc hle⟩
      · obtain ⟨signer, cache, hrun, h2⟩ := (mem_support_runW_requestA request w z).1 hz
        obtain ⟨-, -, hs⟩ := signer_run hc hrun
        rw [h2]
        exact ⟨hs.key.trans hk, hs.param.trans hp, hs.top.trans ht, hs.keyCache⟩

/-- Each computation of `R` keeps the key family of a fixed state. -/
theorem keyFamily_run (initial : StateA) {α : Type} (m : RM C α) :
    Triple (fun w : StagedRun.World C => KeyFamily w.cache initial w.signer) m
      fun _ w => KeyFamily w.cache initial w.signer := by
  have hm : m = (MonadState.get : RM C (RState C)) >>= fun r => (liftM (m.run r) : RM C _) >>= fun p =>
      modify (fun _ => p.2) >>= fun _ => pure p.1 := by
    ext r
    simp
  rw [hm]
  refine Triple.get_bind fun r => ?_
  refine Triple.bind ((keyFamily_lift initial _).mono (fun _ h => h.1) fun _ _ h => h) fun p => ?_
  exact Triple.bind (Triple.modify (post := fun _ w => KeyFamily w.cache initial w.signer) _)
    fun _ => Triple.pure (post := fun _ w => KeyFamily w.cache initial w.signer) _

/-- The replay invariant and the key family of `initial`. -/
def KeyReplay (pk : PublicKeyA) (initial : StateA) (w : StagedRun.World C) : Prop :=
  ReplayInv pk w ∧ KeyFamily w.cache initial w.signer

/-- The replay invariant with the key family meets the obligations. -/
theorem keyObligations (pk : PublicKeyA) (initial : StateA) : Obligations (C := C) pk (KeyReplay pk initial) where
  frame w w' hw hframe := ⟨(replayObligations pk).frame w w' hw.1 hframe, by
    rw [hframe.1, hframe.2.2.1]
    exact hw.2⟩
  query t w hw z hz := ⟨(replayObligations pk).query t w hw.1 z hz, keyFamily_run initial _ w hw.2 z hz⟩
  opening e w hw z hz := ⟨(replayObligations pk).opening e w hw.1 z hz, keyFamily_run initial _ w hw.2 z hz⟩
  find e w hw z hz := ⟨(replayObligations pk).find e w ⟨hw.1.1, hw.2⟩ z hz, keyFamily_run initial _ w hw.1.2 z hz⟩
  sign e w hw z hz := ⟨(replayObligations pk).sign e w ⟨hw.1.1, hw.2⟩ z hz, keyFamily_run initial _ w hw.1.2 z hz⟩
  tree b w hw z hz := ⟨⟨((replayObligations pk).tree b w hw.1 z hz).1, keyFamily_run initial _ w hw.2 z hz⟩,
    ((replayObligations pk).tree b w hw.1 z hz).2⟩
  bind w e m hw hm := ⟨(replayObligations pk).bind w e m hw.1 hm, hw.2⟩
  alternative w e combined seed hw hopen hne hcache :=
    ⟨(replayObligations pk).alternative w e combined seed hw.1 hopen hne hcache, hw.2⟩

/-- The replay invariant with the key family holds after key generation, for the generated state. -/
theorem keyReplay_start (keys : PublicKeyA × StateA) (cache : HashSpec.QueryCache) (sim : SimulatorState C)
    (hkeys : (keys, cache) ∈ support ((simulateQ HashSpec.romImpl schemeA.keyGen).run ∅)) :
    KeyReplay keys.1 keys.2 (⟨RState.init sim, keys.2, [], cache⟩ : StagedRun.World C) :=
  have h := replayInv_start keys cache sim hkeys
  ⟨h, rfl, rfl, rfl, h.2.keyCache⟩

end ThresholdLeanXmss.Reduction.ReplayKey
