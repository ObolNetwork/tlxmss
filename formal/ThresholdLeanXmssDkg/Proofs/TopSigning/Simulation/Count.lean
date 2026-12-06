module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Simulation.Log

/-!
# The count of the calls through the layers of a game
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Mpc

open OracleComp OracleSpec

/-- **The count through the layers of a game.** -/
theorem isQueryBoundP_run_layers {ι κ : Type} {spec : OracleSpec ι} {spec' : OracleSpec κ}
    {F S W : Type} [EmptyCollection W] [Append W] [LawfulAppend W]
    {p : ι → Prop} [DecidablePred p] {q : κ → Prop} [DecidablePred q]
    (impl : QueryImpl spec (StateT F (StateT S (WriterT W (OracleComp spec'))))) (Inv : S → Prop)
    (hinv : ∀ t f s, Inv s → ∀ z ∈ support (((impl t).run f).run s).run, Inv z.1.2)
    (hp : ∀ t, p t → ∀ f s, Inv s → IsQueryBoundP (((impl t).run f).run s).run q 1)
    (hnp : ∀ t, ¬ p t → ∀ f s, Inv s → IsQueryBoundP (((impl t).run f).run s).run q 0)
    {α : Type} (oa : OracleComp spec α) (n : ℕ) (h : IsQueryBoundP oa p n) (f : F) (s : S)
    (hs : Inv s) : IsQueryBoundP (((simulateQ impl oa).run f).run s).run q n := by
  induction oa using OracleComp.inductionOn generalizing n f s with
  | pure x => simp
  | query_bind t next ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
      monadLift_self, id_eq, StateT.run_bind, WriterT.run_bind']
    have hrest : ∀ z ∈ support (((impl t).run f).run s).run,
        IsQueryBoundP ((fun y => (y.1, z.2 ++ y.2)) <$>
          (((simulateQ impl (next z.1.1.1)).run z.1.1.2).run z.1.2).run) q
          (if p t then n - 1 else n) := fun z hz =>
      (isQueryBoundP_map_iff _ _ _).2 (ih z.1.1.1 _ (h.2 z.1.1.1) z.1.1.2 z.1.2 (hinv t f s hs z hz))
    by_cases hpt : p t
    · have hn : 0 < n := h.1.resolve_left (not_not.mpr hpt)
      have hb := isQueryBoundP_bind (hp t hpt f s hs) fun z hz => hrest z hz
      simp only [hpt, ↓reduceIte] at hb
      refine hb.mono (by omega)
    · have hb := isQueryBoundP_bind (hnp t hpt f s hs) fun z hz => hrest z hz
      simp only [hpt, ↓reduceIte, zero_add] at hb
      exact hb

end ThresholdLeanXmss.Mpc

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} (D : Coalition C)

/-- **A charged call** is a byte query whose input belongs to `topDset`. -/
def ChargedOver (w : SeedPriv C) : (DeriveOverSpec (TopX C D)).Domain → Prop
  | .inr (.inl t) => t ∈ topDset D w
  | _ => False

private theorem isQueryBoundP_deriveOverImpl {α : Type} (w : SeedPriv C)
    (oa : OracleComp (DeriveOverSpec (TopX C D)) α) (n : ℕ) (h : IsQueryBoundP oa (ChargedOver D w) n) :
    IsQueryBoundP (simulateQ deriveOverImpl oa) (TopCharged D w) n := by
  refine isQueryBoundP_simulateQ_of_step _ _ _ (fun t => ?_) oa n h
  rcases t with m | t | x
  · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim
  · refine (isQueryBoundP_query_iff _ _ _).2 fun hx => ?_
    have : ChargedOver D w (.inr (.inl t)) := hx
    simp only [this, ite_true]
    exact Nat.one_pos
  · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim

private theorem isQueryBoundP_forgerOver (w : SeedPriv C) (t : (unifSpec + HashSpec).Domain) :
    IsQueryBoundP (forgerOver (X := TopX C D) t) (ChargedOver D w)
      (if IsTopForgerHash HashSpec C (.inl t) then 1 else 0) := by
  rcases t with m | t
  · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim
  · refine (isQueryBoundP_query_iff _ _ _).2 fun _ => ?_
    have : IsTopForgerHash HashSpec C (.inl (.inr t)) := trivial
    simp only [this, ite_true]
    exact Nat.one_pos

/-- Only the forger contributes charged calls when honest handlers preserve the invariant and
make no charged calls. -/
private theorem isQueryBoundP_callRunOver (w : SeedPriv C)
    (hash : Tsig.Hash C (OracleComp (DeriveOverSpec (TopX C D)))) {α : Type}
    (makeTop : Tsig.Dealer C → OracleComp (DeriveOverSpec (TopX C D)) (GenTree × α))
    (answer : α → GenTree → Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (DeriveOverSpec (TopX C D)) ((TopSessionSpec C request × Bool) × Tsig.SignerState C))
    (B : TopForger HashSpec C) (q : ℕ) (hB : ∀ out, IsQueryBoundP (B.main out) (IsTopForgerHash HashSpec C) q)
    (Inv : Tsig.SignerState C → Prop)
    (hmake : ∀ st, Inv st → IsQueryBoundP (makeTop st.dealer) (ChargedOver D w) 0)
    (hcorrupt : ∀ st, Inv st → IsQueryBoundP ((corruptCoalition hash D).run st).run (ChargedOver D w) 0 ∧
      ∀ z ∈ support ((corruptCoalition hash D).run st).run, Inv z.1.2)
    (hoperators : ∀ request st, Inv st →
      IsQueryBoundP ((staticOperators hash request).run st).run (ChargedOver D w) 0 ∧
      ∀ z ∈ support ((staticOperators hash request).run st).run, Inv z.1.2)
    (hanswer : ∀ values top st, Inv st → ∀ request,
      IsQueryBoundP (answer values top st request) (ChargedOver D w) 0 ∧
      ∀ z ∈ support (answer values top st request), Inv z.2)
    (hcheck : ∀ out st x, Inv st →
      IsQueryBoundP (Tsig.checkForgery (Tsig.scheme C hash) out st x) (ChargedOver D w) 0)
    (out : Tsig.PublicOutput) (st : Tsig.SignerState C) (hst : Inv st) :
    IsQueryBoundP (callRunOver hash D forgerOver makeTop answer B out st) (ChargedOver D w) q := by
  unfold callRunOver
  refine (isQueryBoundP_bind (hmake st hst) fun x _ => ?_).mono (by omega : 0 + q ≤ q)
  obtain ⟨top, values⟩ := x
  dsimp only
  refine (isQueryBoundP_bind ?_ fun y _ => ?_ : IsQueryBoundP _ _ (q + (0 + 0))).mono (by omega)
  · rw [StateT.run_bind, StateT.run_bind, WriterT.run_bind']
    refine (isQueryBoundP_bind ?_ fun y hy => ?_ : IsQueryBoundP _ _ (0 + q)).mono (by omega)
    · rw [run_lift_layers]
      exact (isQueryBoundP_map_iff _ _ _).2 (hcorrupt st hst).1
    · rw [run_lift_layers, support_map] at hy
      obtain ⟨y₀, hy₀, rfl⟩ := hy
      refine (isQueryBoundP_map_iff _ _ _).2 ?_
      refine isQueryBoundP_run_layers (callImplOver hash forgerOver (answer values top)) Inv
        (fun t f s hs z hz => ?_) (fun t ht f s hs => ?_) (fun t ht f s hs => ?_) _ q (hB _) _ _
        ((hcorrupt st hst).2 y₀ hy₀)
      · rcases t with t | request | request
        · have e : (((callImplOver hash forgerOver (answer values top) (.inl t)).run f).run s).run =
              (fun a => (((a, (t :: f.1, f.2)), s), ∅)) <$> forgerOver t := by
            simp [callImplOver, StateT.run_monadLift]
          rw [e, support_map] at hz
          obtain ⟨a, -, rfl⟩ := hz
          exact hs
        · rw [show (((callImplOver hash forgerOver (answer values top) (.inr (.inl request))).run f).run
              s).run = (((StateT.lift (staticOperators hash request) :
                StateT (List (unifSpec + HashSpec).Domain × Bool) (GameM _ C) _).run f).run s).run from rfl,
            run_lift_layers, support_map] at hz
          obtain ⟨p, hp, rfl⟩ := hz
          exact (hoperators request s hs).2 p hp
        · have e : (((callImplOver hash forgerOver (answer values top) (.inr (.inr request))).run f).run
              s).run = (fun r => (((r.1.1, (f.1, f.2 || r.1.2)), r.2), ∅)) <$> answer values top s request := by
            simp [callImplOver]
          rw [e, support_map] at hz
          obtain ⟨r, hr, rfl⟩ := hz
          exact (hanswer values top s hs request).2 r hr
      · rcases t with (m | t) | request
        · exact (ht : False).elim
        · have e : (((callImplOver hash forgerOver (answer values top) (.inl (.inr t))).run f).run s).run =
              (fun a => (((a, (.inr t :: f.1, f.2)), s), ∅)) <$> forgerOver (.inr t) := by
            simp [callImplOver, StateT.run_monadLift]
          rw [e]
          have hb := isQueryBoundP_forgerOver D w (.inr t)
          simp only [show IsTopForgerHash HashSpec C (.inl (.inr t)) from trivial, ite_true] at hb
          exact (isQueryBoundP_map_iff _ _ _).2 hb
        · exact (ht : False).elim
      · rcases t with (m | t) | request | request
        · have e : (((callImplOver hash forgerOver (answer values top) (.inl (.inl m))).run f).run s).run =
              (fun a => (((a, (.inl m :: f.1, f.2)), s), ∅)) <$> forgerOver (.inl m) := by
            simp [callImplOver, StateT.run_monadLift]
          rw [e]
          exact (isQueryBoundP_map_iff _ _ _).2
            ((isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim)
        · exact (ht trivial).elim
        · rw [show (((callImplOver hash forgerOver (answer values top) (.inr (.inl request))).run f).run
              s).run = (((StateT.lift (staticOperators hash request) :
                StateT (List (unifSpec + HashSpec).Domain × Bool) (GameM _ C) _).run f).run s).run from rfl,
            run_lift_layers]
          exact (isQueryBoundP_map_iff _ _ _).2 (hoperators request s hs).1
        · have e : (((callImplOver hash forgerOver (answer values top) (.inr (.inr request))).run f).run
              s).run = (fun r => (((r.1.1, (f.1, f.2 || r.1.2)), r.2), ∅)) <$> answer values top s request := by
            simp [callImplOver]
          rw [e]
          exact (isQueryBoundP_map_iff _ _ _).2 (hanswer values top s hs request).1
  · obtain ⟨⟨⟨forgery, calls, bound⟩, st'⟩, log⟩ := y
    dsimp only
    exact isQueryBoundP_bind (hcheck out st _ hst) fun _ _ => isQueryBoundP_pure _ _ _

/-- The keys of a state of the operators are the merged keys on the placeholders `u`. -/
def KeysPlaced (u : {n : KeyName C // Hidden D n} → Seed) (w : SeedPriv C) (st : Tsig.SignerState C) :
    Prop :=
  st.dealer.seeds = (mergePriv D w (placePriv D u)).term ∧
    st.dealer.pairKeys = (mergePriv D w (placePriv D u)).pair

/-- **The honest calls of the named run.** With an encodable committee and placeholders `u`, the
top tree, the top tree of the forger, the corruption, the operators, the top sessions and the
test of the forgery by hidden name make no byte call in `topDset` on the merged keys, and keep
them. -/
def TopHonestCalls : Prop :=
  C.n ≤ 32 → ∀ (u : {n : KeyName C // Hidden D n} → Seed) (publicParam : BitVec 128) (w : SeedPriv C),
    TopPlaceholders D w u →
    IsQueryBoundP (Tsig.topTree (namedOver D u) (Tsig.lanes2 publicParam)
      (mergePriv D w (placePriv D u)).term) (ChargedOver D w) 0 ∧
    (∀ st, KeysPlaced D u w st → IsQueryBoundP (do
        let top ← dealerForgerTop (namedOver D u) true st.dealer
        let pads ← samplePads (C := C)
        pure (top, pads)) (ChargedOver D w) 0) ∧
    (∀ st, KeysPlaced D u w st →
      IsQueryBoundP ((corruptCoalition (namedOver D u) D).run st).run (ChargedOver D w) 0 ∧
      ∀ z ∈ support ((corruptCoalition (namedOver D u) D).run st).run, KeysPlaced D u w z.1.2) ∧
    (∀ request st, KeysPlaced D u w st →
      IsQueryBoundP ((staticOperators (namedOver D u) request).run st).run (ChargedOver D w) 0 ∧
      ∀ z ∈ support ((staticOperators (namedOver D u) request).run st).run, KeysPlaced D u w z.1.2) ∧
    (∀ pads top st, KeysPlaced D u w st → ∀ request,
      IsQueryBoundP (topFlagAnswerOver (namedOver D u) D
        (idealTopPart (namedOver D u) D pads (signatureTarget (namedOver D u) top))
        (dealerSearch (namedOver D u)) top st request) (ChargedOver D w) 0 ∧
      ∀ z ∈ support (topFlagAnswerOver (namedOver D u) D
        (idealTopPart (namedOver D u) D pads (signatureTarget (namedOver D u) top))
        (dealerSearch (namedOver D u)) top st request), KeysPlaced D u w z.2) ∧
    (∀ out st x, KeysPlaced D u w st →
      IsQueryBoundP (Tsig.checkForgery (Tsig.scheme C (namedOver D u)) out st x) (ChargedOver D w) 0)

/-- The count of the named run from the honest calls. -/
private theorem topNamedCount_of_honestCalls (hn : C.n ≤ 32) (h : TopHonestCalls D) : TopNamedCount D := by
  intro B q hB u publicParam w hu
  obtain ⟨htop, hmake, hcorrupt, hoperators, hanswer, hcheck⟩ := h hn u publicParam w hu
  unfold namedCalls
  refine isQueryBoundP_deriveOverImpl D w _ q ((isQueryBoundP_map_iff _ _ _).2 ?_)
  refine (isQueryBoundP_bind htop fun top _ => ?_ : IsQueryBoundP _ _ (0 + (q + 0))).mono (by omega)
  exact isQueryBoundP_bind (isQueryBoundP_callRunOver D w _ _ _ B q hB (KeysPlaced D u w) hmake
    hcorrupt hoperators hanswer hcheck _ _ ⟨rfl, rfl⟩) fun _ _ => isQueryBoundP_pure _ _ _

/-- If honest calls preserve the placed keys and avoid charged queries, the forger's budget
bounds hidden queries. -/
theorem topHiddenCallBound_of_honestCalls (Th : HashInput → HashOutput) (hn : C.n ≤ 32)
    (h : ∀ D : Coalition C, TopHonestCalls D) : TopHiddenCallBound (C := C) Th :=
  topHiddenCallBound_of_count Th hn fun D => topNamedCount_of_honestCalls D hn (h D)

end ThresholdLeanXmss.Dkg.TreeGeneration
