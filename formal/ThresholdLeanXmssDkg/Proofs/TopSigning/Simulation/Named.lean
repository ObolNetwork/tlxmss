module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Simulation.Calls

/-!
# The equation of the named run of Game 4

`DeriveOverSpec X` is the world with hidden calls with the hash calls and the hidden calls in one
summand, so that the pieces of the top games over `unifSpec + hs` run in it.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Mpc

open OracleComp OracleSpec
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)

variable {X : Type}

/-- The world with hidden calls, with the hash calls and the hidden calls in one summand. -/
abbrev DeriveOverSpec (X : Type) := unifSpec + (HashSpec + (X →ₒ HashOutput))

/-- The calls of `DeriveOverSpec X` in the world with hidden calls. -/
def deriveOverImpl : QueryImpl (DeriveOverSpec X) (OracleComp (DeriveSpec X)) := fun t =>
  match t with
  | .inl n => query (spec := DeriveSpec X) (.inl (.inl n))
  | .inr (.inl t) => query (spec := DeriveSpec X) (.inl (.inr t))
  | .inr (.inr x) => query (spec := DeriveSpec X) (.inr x)

/-- The calls of the world with hidden calls in `DeriveOverSpec X`. -/
def deriveBackImpl : QueryImpl (DeriveSpec X) (OracleComp (DeriveOverSpec X)) := fun t =>
  match t with
  | .inl (.inl n) => query (spec := DeriveOverSpec X) (.inl n)
  | .inl (.inr t) => query (spec := DeriveOverSpec X) (.inr (.inl t))
  | .inr x => query (spec := DeriveOverSpec X) (.inr (.inr x))

/-- The calls of the byte world in `DeriveOverSpec X`. -/
def forgerOver : QueryImpl (unifSpec + HashSpec) (OracleComp (DeriveOverSpec X)) := fun t =>
  match t with
  | .inl n => query (spec := DeriveOverSpec X) (.inl n)
  | .inr t => query (spec := DeriveOverSpec X) (.inr (.inl t))

private theorem simulateQ_deriveOverImpl_deriveBackImpl {α : Type} (oa : OracleComp (DeriveSpec X) α) :
    simulateQ deriveOverImpl (simulateQ deriveBackImpl oa) = oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
      rcases t with (n | t) | x <;> simp [deriveBackImpl, deriveOverImpl, ih]

variable [DecidableEq X] (enc : X → HashInput)

/-- The world with hidden calls of `DeriveOverSpec X` written in the byte world. -/
def deriveNamedOverImpl : QueryImpl (DeriveOverSpec X) (OracleComp (unifSpec + HashSpec)) :=
  deriveNamedImpl enc ∘ₛ deriveOverImpl

omit [DecidableEq X] in
/-- Interpreting hidden queries by name preserves computations that use only coins. -/
theorem simulateQ_deriveNamedOverImpl_liftM {β : Type} (x : ProbComp β) :
    simulateQ (deriveNamedOverImpl enc) (liftM x : OracleComp (DeriveOverSpec X) β) = liftM x := by
  rw [QueryImpl.simulateQ_liftM_eq_of_query _ (fun t => liftM (unifSpec.query t)) fun _ => rfl]
  rfl

omit [DecidableEq X] in
/-- Interpreting hidden queries by name forwards the forger's coins and byte queries. -/
theorem simulateQ_deriveNamedOverImpl_forgerOver (t : (unifSpec + HashSpec).Domain) :
    simulateQ (deriveNamedOverImpl enc) (forgerOver (X := X) t) =
      liftM ((unifSpec + HashSpec).query t) := by
  rcases t with n | t <;> simp [forgerOver, deriveNamedOverImpl, deriveOverImpl, deriveNamedImpl]

omit [DecidableEq X] in
private theorem simulateQ_deriveNamedOverImpl_deriveBackImpl {α : Type} (oa : OracleComp (DeriveSpec X) α) :
    simulateQ (deriveNamedOverImpl enc) (simulateQ deriveBackImpl oa) =
      simulateQ (deriveNamedImpl enc) oa := by
  rw [deriveNamedOverImpl, QueryImpl.simulateQ_compose, simulateQ_deriveOverImpl_deriveBackImpl]

end ThresholdLeanXmss.Mpc

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec
open ThresholdLeanXmss.Reduction.MapMonad

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} (D : Coalition C) (u : {n : KeyName C // Hidden D n} → Seed)

/-- The hash calls by hidden name in `DeriveOverSpec`. -/
def namedOver : Tsig.Hash C (OracleComp (DeriveOverSpec (TopX C D))) :=
  Mpc.mapHash (simulateQ deriveBackImpl) (namedTsig D u)

/-- Interpreting named calls with the private keys gives the byte hash with the placeholders
replaced. -/
theorem mapHash_namedOver (v : SeedPriv C) :
    Mpc.mapHash (simulateQ (deriveNamedOverImpl (topEnc D v))) (namedOver D u) =
      relabelTsig (topPlaceMap D u v) (Tsig.romHash C) := by
  rw [← mapHash_namedTsig D u v]
  simp only [namedOver, Mpc.mapHash, simulateQ_deriveNamedOverImpl_deriveBackImpl]
  rfl

private theorem topTree_namedOver (v : SeedPriv C) (publicParam : PublicParam) (seeds : C.Term → Seed) :
    simulateQ (deriveNamedOverImpl (topEnc D v)) (Tsig.topTree (namedOver D u) publicParam seeds) =
      Tsig.topTree (relabelTsig (topPlaceMap D u v) (Tsig.romHash C)) publicParam seeds :=
  (topTree_map_monad _ (simulateQ_pure _) (simulateQ_bind _) _ publicParam seeds).trans
    (congrArg (fun hash => Tsig.topTree hash publicParam seeds) (mapHash_namedOver D u v))

/-- **The named rows run** uses placeholder keys and outputs the list of the forger's byte
queries. -/
def namedCalls (B : TopForger HashSpec C) (publicParam : BitVec 128) (w : SeedPriv C) :
    OracleComp (DeriveSpec (TopX C D)) (List HashInput) :=
  simulateQ deriveOverImpl ((fun y => y.2.filterMap Sum.getRight?) <$> do
    let top ← Tsig.topTree (namedOver D u) (Tsig.lanes2 publicParam) (mergePriv D w (placePriv D u)).term
    let calls ← callRunOver (namedOver D u) D forgerOver
      (fun dealer => do
        let top ← dealerForgerTop (namedOver D u) true dealer
        let pads ← samplePads
        pure (top, pads))
      (fun pads top => topFlagAnswerOver (namedOver D u) D
        (idealTopPart (namedOver D u) D pads (signatureTarget (namedOver D u) top))
        (dealerSearch (namedOver D u)) top) B
      ⟨⟨top.root, Tsig.lanes2 publicParam⟩, top⟩
      ⟨⟨Tsig.lanes2 publicParam, (mergePriv D w (placePriv D u)).term,
        (mergePriv D w (placePriv D u)).pair, top⟩, ∅, fun _ => none, fun _ => none⟩
    pure (top, calls))

/-- Under the hidden private values, the named run gives the rows game's list of forger queries
on placeholders. -/
private theorem namedCalls_eq (B : TopForger HashSpec C) (publicParam : BitVec 128) (w v : SeedPriv C) :
    simulateQ (deriveNamedImpl (topEnc D v)) (namedCalls D u B publicParam w) =
      (fun y => y.2.filterMap Sum.getRight?) <$> topPlaceCalls D B publicParam w u v := by
  have hlift : ∀ {β : Type} (x : ProbComp β), simulateQ (deriveNamedOverImpl (topEnc D v))
      (liftM x : OracleComp (DeriveOverSpec (TopX C D)) β) = liftM x :=
    fun x => simulateQ_deriveNamedOverImpl_liftM (topEnc D v) x
  rw [namedCalls, ← QueryImpl.simulateQ_compose, ← deriveNamedOverImpl]
  simp only [simulateQ_map, simulateQ_bind, simulateQ_pure,
    topTree_namedOver,
    callRunOver_map, dealerForgerTop_map _ hlift, samplePads_map _ hlift, topFlagAnswerOver_map,
    idealTopPart_map, signatureTarget_map, dealerSearch_map, mapHash_namedOver,
    simulateQ_deriveNamedOverImpl_forgerOver, topFlagAnswerOver_hashSpec, callRunOver_hashSpec]
  rfl

variable (Th : HashInput → HashOutput)

/-- **The named query contract** bounds charged queries by the forger's hash budget and requires
the log to contain each charged input in the output. -/
def TopNamedCountLog : Prop :=
  ∀ (B : TopForger HashSpec C) (q : ℕ),
    (∀ out, IsQueryBoundP (B.main out) (IsTopForgerHash HashSpec C) q) →
    ∀ (u : {n : KeyName C // Hidden D n} → Seed) (publicParam : BitVec 128) (w : SeedPriv C),
      TopPlaceholders D w u →
        IsQueryBoundP (namedCalls D u B publicParam w) (TopCharged D w) q ∧
        ∀ z ∈ support ((simulateQ (deriveIdealImpl (topDset D w))
            (namedCalls D u B publicParam w)).run ⟨baseCache Th, ∅, []⟩), ∀ t ∈ z.1,
              t ∈ topDset D w → t ∈ z.2.log

/-- The count and log contract supplies the named run for the hidden query bound. -/
private theorem topNamedCalls_of_countLog (h : TopNamedCountLog D Th) : TopNamedCalls D Th := by
  intro B q hq u
  refine ⟨fun publicParam w => if TopPlaceholders D w (u w) then namedCalls D (u w) B publicParam w
    else pure [], fun publicParam w => ?_, fun publicParam w => ?_, fun publicParam w v hu => ?_⟩
  · by_cases hu : TopPlaceholders D w (u w)
    · simp only [hu, ↓reduceIte]
      exact (h B q hq (u w) publicParam w hu).1
    · simp only [hu, ↓reduceIte]
      exact isQueryBoundP_pure _ _ _
  · by_cases hu : TopPlaceholders D w (u w)
    · simp only [hu, ↓reduceIte]
      exact (h B q hq (u w) publicParam w hu).2
    · simp only [hu, ↓reduceIte]
      intro z hz t ht
      simp at hz
      rw [hz] at ht
      simp at ht
  · simp only [hu, ↓reduceIte]
    exact namedCalls_eq D (u w) B publicParam w v

/-- The named run's count and log imply the hidden query bound within the quorum encoding limit.
-/
theorem topHiddenCallBound_of_countLog (hn : C.n ≤ 32) (h : ∀ D : Coalition C, TopNamedCountLog D Th) :
    TopHiddenCallBound (C := C) Th :=
  topHiddenCallBound_of_namedCalls Th hn fun D => topNamedCalls_of_countLog D Th (h D)

end ThresholdLeanXmss.Dkg.TreeGeneration
