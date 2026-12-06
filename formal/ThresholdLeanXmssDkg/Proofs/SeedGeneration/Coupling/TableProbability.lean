module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.TableEncodeRun

/-!
# From the ideal query log to programming errors

In the ideal commitment game, the log covers the public cache within the query budget. This
bounds early reads and conflicting writes.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys

variable {C : Committee} {E : Type}

/-- An independent draw can precede the first computation without changing the event
probability. -/
private theorem prEvent_run_lift_swap {α β γ : Type} (X : SetupM C α) (mp : ProbComp γ)
    (R : α → γ → SetupM C β) (init : TableState C) (cache : HashSpec.QueryCache)
    (Q : γ → β → Prop) :
    Pr{let z ← (simulateQ HashSpec.romImpl ((X >>= fun a => (StateT.lift (liftM mp) : SetupM C γ) >>=
        fun g => (fun b => (g, b)) <$> R a g).run' init)).run' cache}[Q z.1 z.2] =
      Pr{let g ← mp
         let z ← (simulateQ HashSpec.romImpl ((X >>= fun a => R a g).run' init)).run' cache}[Q g z] := by
  simp only [StateT.run'_eq, StateT.run_bind, StateT.run_lift, StateT.run_map, simulateQ_map,
    simulateQ_bind, bind_assoc, pure_bind, map_bind, Functor.map_map]
  simp only [prEvent_norm, simulateQ_romImpl_liftM_run, bind_map_left]
  rw [prEvent_bind_bind_swap]

section Law

variable (aes : Aes) (D : Coalition C)

/-- The part of `setupNormalWith` after the start of the adversary. -/
private def normalRest (A : NetAdversary (StreamWorld HashSpec C) C E) (state : A.State)
    (parts : C.Party → Parts C) :
    SetupM C (List (HashInput × HashOutput) × (C.Party → C.Party → Option (Msg E))) := do
  let commitments ← OverPermutation.sequenceFin fun i => if i ∈ D.1 then pure [] else
    (byteWorld (C := C) aes).roles.honest
      (commitQueries ((byteWorld (C := C) aes).emulatedHash D) .seedGen i (parts i))
  let r ← (byteWorld (C := C) aes).roles.adversary (A.round state fun c i =>
    if c ∈ D.1 ∧ i ∉ D.1 then commitOutbox i (commitments i) c else none)
  let log ← (fun s => s.log) <$> get
  pure (log, r.2)

private theorem setupNormalWith_eq (A : NetAdversary (StreamWorld HashSpec C) C E)
    (parts : C.Party → Parts C) :
    setupNormalWith aes D A parts = (byteWorld (C := C) aes).roles.adversary A.start >>= fun state =>
      normalRest aes D A state parts := rfl

private theorem setupPrefixNormal_eq (A : NetAdversary (StreamWorld HashSpec C) C E) :
    setupPrefixNormal aes D A = (byteWorld (C := C) aes).roles.adversary A.start >>= fun state =>
      (StateT.lift (liftM allParts) : SetupM C (C.Party → Parts C)) >>= fun parts =>
        (fun z => (parts, z)) <$> normalRest aes D A state parts := by
  unfold setupPrefixNormal normalRest
  simp only [byteWorld_honest_liftComp, map_bind, map_pure, bind_map_left]
  rfl

/-- The parts, the log and the messages of `setupPrefix` have the law of the parts and of the
output of `setupEnc` in the real game of `commitEncoding`. -/
private theorem prEvent_setupPrefix_eq_enc (hn : C.n ≤ 256) (A : NetAdversary (StreamWorld HashSpec C) C E)
    (cache : HashSpec.QueryCache)
    (P : (C.Party → Parts C) → List (HashInput × HashOutput) →
      (C.Party → C.Party → Option (Msg E)) → Prop) :
    Pr{let z ← (simulateQ HashSpec.romImpl
        ((setupPrefix aes D A).run' ⟨∅, ∅, ∅, [], []⟩)).run' cache}[P z.1 z.2.2.log z.2.1.2.2] =
      Pr{let own ← allParts (C := C)
         let z ← (simulateQ ((commitEncoding hn D).realImpl own)
           ((setupEnc D A).run' ⟨cache, ∅, ∅, [], []⟩)).run ∅}[P own z.1.1 z.1.2] := by
  have hmap : Pr{let z ← (simulateQ HashSpec.romImpl
      ((setupPrefix aes D A).run' ⟨∅, ∅, ∅, [], []⟩)).run' cache}[P z.1 z.2.2.log z.2.1.2.2] =
      Pr{let z ← (simulateQ HashSpec.romImpl
        ((setupPrefixNormal aes D A).run' ⟨∅, ∅, ∅, [], []⟩)).run' cache}[P z.1 z.2.1 z.2.2] := by
    rw [← setupPrefix_map_eq_normal]
    simp only [StateT.run'_eq, StateT.run_map, Functor.map_map, simulateQ_map, StateT.run_map,
      prEvent_norm]
  rw [hmap, setupPrefixNormal_eq]
  rw [prEvent_run_lift_swap _ _ (fun state parts => normalRest aes D A state parts) _ _
    (fun parts z => P parts z.1 z.2)]
  refine prEvent_bind_congr_of_support _ _ _ fun own _ => ?_
  have h := encRel_setupEnc aes D hn A own ⟨∅, ∅, ∅, [], []⟩ cache
  simp only [← setupNormalWith_eq] at h ⊢
  simp only [StateT.run'_eq, simulateQ_map, StateT.run_map, h, prEvent_norm, Functor.map_map]

end Law

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing

end

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E : Type}

section Logged

variable (circuits : RowCircuits) (settings : Settings) (ceremonies : ℕ)

/-- **The ideal game logs its public calls**. In the ideal game of `commitEncoding`, the log of
`setupEnc` has at most `q` entries and holds each input of the public cache. -/
def SetupEncLogged : Prop :=
  ∀ (D : Coalition C) (A : DkgForger HashSpec C E) (q : ℕ),
    DkgForgerHashBounded circuits settings ceremonies A q → ∀ cache : HashSpec.QueryCache,
      ∀ z ∈ support ((simulateQ (SecretEncoding.idealImpl HashSpec (HonestPair D) HashOutput)
          ((setupEnc D (liftNet A.net)).run' ⟨cache, ∅, ∅, [], []⟩)).run (∅, ∅)),
        z.1.1.length ≤ q ∧ ∀ x : HashInput, (z.2.1 x).isSome → ∃ e ∈ z.1.1, e.1 = x

private theorem setupPrefixEncoded_of_logged (aes : Aes) (hn : C.n ≤ 256)
    (h : SetupEncLogged circuits settings ceremonies (C := C) (E := E)) :
    SetupPrefixEncoded aes circuits settings ceremonies hn (C := C) (E := E) :=
  fun D A q hq cache => ⟨(setupEnc D (liftNet A.net)).run' ⟨cache, ∅, ∅, [], []⟩,
    prEvent_setupPrefix_eq_enc aes D hn (liftNet A.net) cache, h D A q hq cache⟩

/-- The bounded log in the ideal game gives the hiding comparison for the coalition's views
when headers are unique. -/
theorem setupViewsHidden_of_logged (aes : Aes) (hn : C.n ≤ 256)
    (h : SetupEncLogged circuits settings ceremonies (C := C) (E := E)) :
    SetupViewsHidden aes circuits settings ceremonies (C := C) (E := E) :=
  setupViewsHidden_of_encoded aes circuits settings ceremonies hn
    (setupPrefixEncoded_of_logged circuits settings ceremonies aes hn h)

end Logged

section Rare

variable [Field E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (circuits : RowCircuits)
  (settings : Settings) (ceremonies : ℕ)

/-- When operator indices fit in a byte, coverage of the public cache by the ideal log implies
the early-cell bound. -/
theorem earlyCellRare_of_logged (hn : C.n ≤ 256)
    (h : SetupEncLogged circuits settings ceremonies (C := C) (E := E)) :
    EarlyCellRare aes Th K circuits settings ceremonies :=
  earlyCellRare_of_setup aes Th K circuits settings ceremonies
    (earlyCellSetupRare_of_run aes Th circuits settings ceremonies
      (earlyCellRunRare_of_hidden aes circuits settings ceremonies hn
        (setupViewsHidden_of_logged circuits settings ceremonies aes hn h)))

/-- When operator indices fit in a byte, coverage of the public cache by the ideal log implies
the conflicting-write bound. -/
theorem cellsCollideRare_of_logged (hn : C.n ≤ 256)
    (h : SetupEncLogged circuits settings ceremonies (C := C) (E := E)) :
    CellsCollideRare aes Th K circuits settings ceremonies :=
  cellsCollideRare_of_setup aes Th K circuits settings ceremonies
    (cellsCollideSetupRare_of_run aes Th circuits settings ceremonies
      (cellsCollideRunRare_of_hit aes circuits settings ceremonies
        (collideGuessRunHit_of_hidden aes circuits settings ceremonies hn
          (setupViewsHidden_of_logged circuits settings ceremonies aes hn h))))

end Rare

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing
