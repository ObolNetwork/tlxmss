module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Matching.Honest

/-!
# Signing parts and masked rows on matched cells

The ideal laws for the parts and rows give the corresponding comparisons of the real games up to
a query at a hidden input.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} (D : Coalition C) (Th : HashInput → HashOutput)

/-- The real run from the base cache is the ideal run on the matched cells with the event or a
logged matched hidden input, for an event of the output that holds at each logged matched hidden
input of the real run with a log. -/
private theorem prEvent_run'_deriveReal_eq_matched (hn : C.n ≤ 32) {w v : SeedPriv C} (hg : TopGood D w v)
    {α : Type} (oa : OracleComp (DeriveSpec (TopX C D)) α) (A : α → Prop)
    (hA : ∀ z ∈ support ((simulateQ (deriveLogImpl (fun x : {x // TopMatched D x} => topEnc D v x.1)
        (topDset D w)) (simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) oa)).run
        (baseCache Th, [])),
      DeriveLogBad (fun x : {x // TopMatched D x} => topEnc D v x.1) z.2 → A z.1) :
    Pr{let z ← (simulateQ (deriveRealImpl (topEnc D v)) oa).run' (baseCache Th)}[A z] =
      Pr{let z ← (simulateQ (deriveIdealImpl (topDset D w))
          (simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) oa)).run ⟨baseCache Th, ∅, []⟩}[
        A z.1 ∨ DeriveBad (fun x : {x // TopMatched D x} => topEnc D v x.1) z.2] := by
  rw [← simulateQ_deriveReal_restrict (topEnc D v) (TopMatched D) oa]
  exact prEvent_deriveReal_eq_or_bad ((topEnc_injective hn hg).comp Subtype.val_injective)
    (fun x => topEnc_mem hg x.1) _ (fun x => baseCache_topEnc Th v x.1) _ A hA

variable {D}

/-- A logged matched hidden input in a listed log is a listed hash call of the forger at a hidden
input of the dealer on the merged keys. -/
private theorem exists_hiddenCall_of_listed (hn : C.n ≤ 32) {w v : SeedPriv C} (hg : TopGood D w v)
    (publicParam : PublicParam) (top : Tsig.TopTree) {calls : List (unifSpec + HashSpec).Domain}
    {l : List HashInput} (hl : ListedOrExtra (UnmatchedInput D v) [] calls l)
    (hb : ∃ t ∈ l, ∃ x : {x // TopMatched D x}, topEnc D v x.1 = t) :
    ∃ t ∈ calls, IsHiddenCall D ⟨publicParam, (mergePriv D w v).term, (mergePriv D w v).pair, top⟩ t := by
  obtain ⟨t, ht, x, rfl⟩ := hb
  rcases hl _ ht with h | h | ⟨x', hx', e⟩
  · exact (List.not_mem_nil h).elim
  · exact ⟨_, h, (isHiddenCall_iff_matched D _ _ _).2 ⟨x, rfl⟩⟩
  · exact (hx' (topEnc_injective hn hg e ▸ x.2)).elim

/-- In the real run with a log of a named flag body whose log is listed, a logged matched hidden
input sets the hit flag. -/
private theorem callFlags_hit_of_listed (hn : C.n ≤ 32) {w v : SeedPriv C} (hg : TopGood D w v)
    (publicParam : BitVec 128)
    (oa : OracleComp (DeriveOverSpec (TopX C D))
      (Tsig.TopTree × Bool × List (unifSpec + HashSpec).Domain × Bool))
    (hlisted : ∀ z ∈ support ((simulateQ ((deriveLogImpl (fun x : {x // TopMatched D x} => topEnc D v x.1)
        (topDset D w) ∘ₛ deriveRestrictImpl (topEnc D v) (TopMatched D)) ∘ₛ deriveOverImpl) oa).run
        (baseCache Th, [])), ListedOrExtra (UnmatchedInput D v) [] z.1.2.2.1 z.2.2) :
    ∀ z ∈ support ((simulateQ (deriveLogImpl (fun x : {x // TopMatched D x} => topEnc D v x.1)
        (topDset D w)) (simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D))
          (simulateQ deriveOverImpl oa))).run (baseCache Th, [])),
      DeriveLogBad (fun x : {x // TopMatched D x} => topEnc D v x.1) z.2 →
        (callFlags D ⟨Tsig.lanes2 publicParam, (mergePriv D w v).term, (mergePriv D w v).pair, z.1.1⟩
          z.1.2).2.1 = true := by
  intro z hz hb
  have e : simulateQ ((deriveLogImpl (fun x : {x // TopMatched D x} => topEnc D v x.1) (topDset D w) ∘ₛ
      deriveRestrictImpl (topEnc D v) (TopMatched D)) ∘ₛ deriveOverImpl) oa =
      simulateQ (deriveLogImpl (fun x : {x // TopMatched D x} => topEnc D v x.1) (topDset D w))
        (simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl oa)) := by
    simp only [QueryImpl.simulateQ_compose]
  rw [← e] at hz
  obtain ⟨t, ht, h⟩ := exists_hiddenCall_of_listed hn hg (Tsig.lanes2 publicParam) z.1.1
    (hlisted z hz) hb
  simp only [callFlags, Bool.or_eq_true, decide_eq_true_eq]
  exact Or.inr ⟨t, ht, h⟩

variable (D) in
/-- **The ideal parts bound** compares wins or logged hidden inputs on matched cells. The
simulated parts game also counts hits. -/
def TopPartsIdealLaw : Prop :=
  C.n ≤ 32 → ∀ (B : TopForger HashSpec C) (publicParam : BitVec 128) (w v : SeedPriv C)
    (u : {n : KeyName C // Hidden D n} → Seed), TopPlaceholders D w u → TopGood D w v →
    Pr{let z ← (simulateQ (deriveIdealImpl (topDset D w))
        (simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl
          (forgeryBodyOver (namedOver D u) D forgerOver B publicParam
            (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair)))).run
        ⟨baseCache Th, ∅, []⟩}[z.1 = true ∨
          DeriveBad (fun x : {x // TopMatched D x} => topEnc D v x.1) z.2] ≤
      Pr{let z ← (simulateQ (deriveIdealImpl (topDset D w))
          (simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl
            (partsCallBodyOver (namedOver D u) D forgerOver B publicParam
              (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair)))).run
          ⟨baseCache Th, ∅, []⟩}[winOrHit (callFlags D ⟨Tsig.lanes2 publicParam,
            (mergePriv D w v).term, (mergePriv D w v).pair, z.1.1⟩ z.1.2) = true ∨
          DeriveBad (fun x : {x // TopMatched D x} => topEnc D v x.1) z.2]

/-- The right side of `TopPartsMatchedStep` is the right side of `TopPartsIdealLaw`. -/
private theorem prEvent_partsCallBodyOver_eq_ideal (hn : C.n ≤ 32) (B : TopForger HashSpec C)
    (publicParam : BitVec 128) {w v : SeedPriv C} (u : {n : KeyName C // Hidden D n} → Seed)
    (hg : TopGood D w v) :
    Pr{let y ← (simulateQ (deriveRealImpl (topEnc D v)) (simulateQ deriveOverImpl
        (partsCallBodyOver (namedOver D u) D forgerOver B publicParam
          (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair))).run'
        (baseCache Th)}[winOrHit (callFlags D ⟨Tsig.lanes2 publicParam, (mergePriv D w v).term,
          (mergePriv D w v).pair, y.1⟩ y.2) = true] =
      Pr{let z ← (simulateQ (deriveIdealImpl (topDset D w))
          (simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl
            (partsCallBodyOver (namedOver D u) D forgerOver B publicParam
              (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair)))).run
          ⟨baseCache Th, ∅, []⟩}[winOrHit (callFlags D ⟨Tsig.lanes2 publicParam,
            (mergePriv D w v).term, (mergePriv D w v).pair, z.1.1⟩ z.1.2) = true ∨
          DeriveBad (fun x : {x // TopMatched D x} => topEnc D v x.1) z.2] :=
  prEvent_run'_deriveReal_eq_matched D Th hn hg _ _ fun z hz hb => by
    have h := callFlags_hit_of_listed Th hn hg publicParam _
      (partsCallBodyOver_listed hn (logsCharged_restrict v _ Prod.snd (deriveLog_logsIn _ _)) B
        publicParam _) z hz hb
    simp only [winOrHit, h, Bool.or_true]

/-- The ideal parts law implies the parts comparison on matched cells. -/
private theorem topPartsMatchedStep_iff_idealLaw : TopPartsMatchedStep D Th ↔ TopPartsIdealLaw D Th := by
  constructor
  · intro h hn B publicParam w v u hu hg
    exact (h hn B publicParam w v u hu hg).trans
      (le_of_eq (prEvent_partsCallBodyOver_eq_ideal Th hn B publicParam u hg))
  · intro h hn B publicParam w v u hu hg
    exact (h hn B publicParam w v u hu hg).trans
      (le_of_eq (prEvent_partsCallBodyOver_eq_ideal Th hn B publicParam u hg).symm)

variable (D) in
/-- **The ideal row law** gives equal probabilities of a flag or a logged hidden input with
dealer rows and simulated rows. -/
def TopRowsIdealLaw : Prop :=
  C.n ≤ 32 → ∀ (B : TopForger HashSpec C) (publicParam : BitVec 128) (w v : SeedPriv C)
    (u : {n : KeyName C // Hidden D n} → Seed), TopPlaceholders D w u → TopGood D w v →
    Pr{let z ← (simulateQ (deriveIdealImpl (topDset D w))
        (simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl
          (searchCallBodyOver (namedOver D u) D forgerOver B publicParam
            (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair)))).run
        ⟨baseCache Th, ∅, []⟩}[anyFlag (callFlags D ⟨Tsig.lanes2 publicParam,
          (mergePriv D w v).term, (mergePriv D w v).pair, z.1.1⟩ z.1.2) = true ∨
        DeriveBad (fun x : {x // TopMatched D x} => topEnc D v x.1) z.2] =
      Pr{let z ← (simulateQ (deriveIdealImpl (topDset D w))
          (simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl
            (rowsCallBodyOver (namedOver D u) D forgerOver B false publicParam
              (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair)))).run
          ⟨baseCache Th, ∅, []⟩}[anyFlag (callFlags D ⟨Tsig.lanes2 publicParam,
            (mergePriv D w v).term, (mergePriv D w v).pair, z.1.1⟩ z.1.2) = true ∨
          DeriveBad (fun x : {x // TopMatched D x} => topEnc D v x.1) z.2]

/-- The left side of `TopRowsNamedStep` is the left side of `TopRowsIdealLaw`. -/
private theorem prEvent_searchCallBodyOver_eq_ideal (hn : C.n ≤ 32) (B : TopForger HashSpec C)
    (publicParam : BitVec 128) {w v : SeedPriv C} (u : {n : KeyName C // Hidden D n} → Seed)
    (hg : TopGood D w v) :
    Pr{let y ← (simulateQ (deriveRealImpl (topEnc D v)) (simulateQ deriveOverImpl
        (searchCallBodyOver (namedOver D u) D forgerOver B publicParam
          (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair))).run'
        (baseCache Th)}[anyFlag (callFlags D ⟨Tsig.lanes2 publicParam, (mergePriv D w v).term,
          (mergePriv D w v).pair, y.1⟩ y.2) = true] =
      Pr{let z ← (simulateQ (deriveIdealImpl (topDset D w))
          (simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl
            (searchCallBodyOver (namedOver D u) D forgerOver B publicParam
              (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair)))).run
          ⟨baseCache Th, ∅, []⟩}[anyFlag (callFlags D ⟨Tsig.lanes2 publicParam,
            (mergePriv D w v).term, (mergePriv D w v).pair, z.1.1⟩ z.1.2) = true ∨
          DeriveBad (fun x : {x // TopMatched D x} => topEnc D v x.1) z.2] :=
  prEvent_run'_deriveReal_eq_matched D Th hn hg _ _ fun z hz hb => by
    have h := callFlags_hit_of_listed Th hn hg publicParam _
      (searchCallBodyOver_listed hn (logsCharged_restrict v _ Prod.snd (deriveLog_logsIn _ _)) B
        publicParam _) z hz hb
    simp only [anyFlag, h, Bool.or_true, Bool.true_or]

/-- The right side of `TopRowsNamedStep` is the right side of `TopRowsIdealLaw`. -/
private theorem prEvent_rowsCallBodyOver_eq_ideal (hn : C.n ≤ 32) (B : TopForger HashSpec C)
    (publicParam : BitVec 128) {w v : SeedPriv C} (u : {n : KeyName C // Hidden D n} → Seed)
    (hg : TopGood D w v) :
    Pr{let y ← (simulateQ (deriveRealImpl (topEnc D v)) (simulateQ deriveOverImpl
        (rowsCallBodyOver (namedOver D u) D forgerOver B false publicParam
          (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair))).run'
        (baseCache Th)}[anyFlag (callFlags D ⟨Tsig.lanes2 publicParam, (mergePriv D w v).term,
          (mergePriv D w v).pair, y.1⟩ y.2) = true] =
      Pr{let z ← (simulateQ (deriveIdealImpl (topDset D w))
          (simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl
            (rowsCallBodyOver (namedOver D u) D forgerOver B false publicParam
              (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair)))).run
          ⟨baseCache Th, ∅, []⟩}[anyFlag (callFlags D ⟨Tsig.lanes2 publicParam,
            (mergePriv D w v).term, (mergePriv D w v).pair, z.1.1⟩ z.1.2) = true ∨
          DeriveBad (fun x : {x // TopMatched D x} => topEnc D v x.1) z.2] :=
  prEvent_run'_deriveReal_eq_matched D Th hn hg _ _ fun z hz hb => by
    have h := callFlags_hit_of_listed Th hn hg publicParam _
      (rowsCallBodyOver_listed hn (logsCharged_restrict v _ Prod.snd (deriveLog_logsIn _ _)) B
        false publicParam _) z hz hb
    simp only [anyFlag, h, Bool.or_true, Bool.true_or]

/-- The ideal row law implies the row comparison on dealer draws within the quorum encoding
limit. -/
private theorem topRowsNamedStep_iff_idealLaw (hn : C.n ≤ 32) : TopRowsNamedStep D Th ↔ TopRowsIdealLaw D Th := by
  constructor
  · intro h _ B publicParam w v u hu hg
    rw [← prEvent_searchCallBodyOver_eq_ideal Th hn B publicParam u hg,
      ← prEvent_rowsCallBodyOver_eq_ideal Th hn B publicParam u hg]
    exact h B publicParam w v u hu hg
  · intro h B publicParam w v u hu hg
    rw [prEvent_searchCallBodyOver_eq_ideal Th hn B publicParam u hg,
      prEvent_rowsCallBodyOver_eq_ideal Th hn B publicParam u hg]
    exact h hn B publicParam w v u hu hg

/-- `topSessionEmulation` within the quorum encoding limit from the two law identities in the
ideal world on the matched cells and the joint identity. -/
theorem topSessionEmulation_of_idealLaws (hn : C.n ≤ 32)
    (parts : ∀ D : Coalition C, TopPartsIdealLaw D Th) (rows : ∀ D : Coalition C, TopRowsIdealLaw D Th)
    (joint : TopJointIdentity (C := C) Th) : topSessionEmulation (C := C) Th :=
  topSessionEmulation_of_namedSteps Th hn
    (fun D => topPartsNamedStep_of_matched D Th ((topPartsMatchedStep_iff_idealLaw Th).2 (parts D)))
    (fun D => (topRowsNamedStep_iff_idealLaw Th hn).2 (rows D)) joint

end ThresholdLeanXmss.Dkg.TreeGeneration
