module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Shares.SigningPartsLaw

/-!
# Simulated parts of honest quorum operators

Only the last honest operator needs the target value. The other honest operators return their
pads as in Game 2 of PRAWNS Theorem 5.1.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration.TopParts

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput ofFnInOrder)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

section Same

variable {X : Type} [DecidableEq X] {Dset : Set HashInput} {enc : X → HashInput} {p : X → Prop}
  {G : DeriveState {x // p x} → Prop}

/-- **The lift of equal laws through the run of a forger, for two handlers of one type**, when
each step gives equal laws in each context from each inner state with the invariant `Inv` and the
first handler keeps `Inv`. -/
theorem lawEq_simulateQ_same {κ : Type} {spec : OracleSpec.{0, 0} κ} {F S W : Type}
    [EmptyCollection W] [Append W] [LawfulAppend W]
    (inner₁ inner₂ : QueryImpl spec (StateT F (StateT S (WriterT W (OracleComp (DeriveOverSpec X))))))
    (hG : RunConsistent Dset enc p G) (Inv : S → Prop)
    (step : ∀ t f s, Inv s →
      LawEqOn Dset enc p G (((inner₁ t).run f).run s).run (((inner₂ t).run f).run s).run)
    (keep : ∀ t f s, Inv s → ∀ z ∈ support (((inner₁ t).run f).run s).run, Inv z.1.2)
    {α : Type} (oa : OracleComp spec α) :
    ∀ (f : F) (s : S), Inv s → LawEqOn Dset enc p G (((simulateQ inner₁ oa).run f).run s).run
      (((simulateQ inner₂ oa).run f).run s).run := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro f s _
    exact LawEqOn.refl _
  | query_bind t k ih =>
    intro f s hs
    rw [simulateQ_query_bind, simulateQ_query_bind]
    simp only [StateT.run_bind, WriterT.run_bind']
    refine (LawEqOn.bind_right hG _ fun z hz =>
      (ih z.1.1.1 z.1.1.2 z.1.2 (keep t f s hs z hz)).map (Prod.map id (z.2 ++ ·))).trans ?_
    exact (step t f s hs).bind_left _

end Same

/-- The top point of top key `b` at the chain position `c`, or the randomizer point for `none`. -/
def padPoint (b : Fin (2 ^ LAYER_HEIGHT)) : Option (Fin V × Fin CHAIN_LENGTH) → Tsig.Point
  | none => .randomizer .top (topKey b)
  | some (l, mu) => .chain .top (topKey b) l mu

/-- The pad point recovers the original choice of randomizer or chain position. -/
theorem pointCell_padPoint (b : Fin (2 ^ LAYER_HEIGHT)) (c : Option (Fin V × Fin CHAIN_LENGTH)) :
    pointCell (padPoint b c) = c := by
  rcases c with _ | ⟨l, mu⟩ <;> rfl

section Congr

variable {X : Type} [DecidableEq X] {Dset : Set HashInput} {enc : X → HashInput} {p : X → Prop}
  {G : DeriveState {x // p x} → Prop} (hG : RunConsistent Dset enc p G)
include hG

/-- Two vectors of computations with equal laws in each context at each entry. -/
private theorem ofFnInOrder_lawEq {β : Type} :
    ∀ {n : ℕ} (f g : Fin n → OracleComp (DeriveOverSpec X) β), (∀ l, LawEqOn Dset enc p G (f l) (g l)) →
      LawEqOn Dset enc p G (ofFnInOrder n f) (ofFnInOrder n g)
  | 0, _, _, _ => by
    simp only [EthLib.Cryptography.HashSig.ofFnInOrder_zero]
    exact LawEqOn.refl _
  | n + 1, f, g, h => by
    rw [EthLib.Cryptography.HashSig.ofFnInOrder_succ, EthLib.Cryptography.HashSig.ofFnInOrder_succ]
    refine (LawEqOn.bind_right hG _ fun head _ =>
      (ofFnInOrder_lawEq (fun i => f i.succ) (fun i => g i.succ) fun l => h l.succ).bind_left _).trans ?_
    exact (h 0).bind_left _

variable {C : Committee} (hash : Tsig.Hash C (OracleComp (DeriveOverSpec X)))

omit hG in
/-- The binding event with two evaluators that have equal laws in each context at the top points
of its top key. -/
private theorem bindingEventOver_lawEq (e₁ e₂ : Tsig.Point → OracleComp (DeriveOverSpec X) Digest)
    (b : Fin (2 ^ LAYER_HEIGHT)) (he : ∀ c, LawEqOn Dset enc p G (e₁ (padPoint b c)) (e₂ (padPoint b c)))
    (publicParam : PublicParam) (J : C.Quorum) (i : C.Party) (top : GenTree) (parts : C.Party → Digest)
    (ρ : Digest) :
    LawEqOn Dset enc p G (bindingEventOver hash e₁ publicParam J i top b parts ρ)
      (bindingEventOver hash e₂ publicParam J i top b parts ρ) := by
  unfold bindingEventOver
  exact (he none).bind_left _

/-- Round 2 of a top session with two evaluators that have equal laws in each context at the top
points of its top key. -/
private theorem topSignRound2_lawEq (e₁ e₂ : Tsig.Point → OracleComp (DeriveOverSpec X) Digest)
    (b : Fin (2 ^ LAYER_HEIGHT)) (he : ∀ c, LawEqOn Dset enc p G (e₁ (padPoint b c)) (e₂ (padPoint b c)))
    (search : Digest → OracleComp (DeriveOverSpec X) (Option (Randomizer × Vector (Fin CHAIN_LENGTH) V)))
    (publicParam : PublicParam) (J : C.Quorum) (i : C.Party) (top : GenTree) (parts : C.Party → Digest) :
    LawEqOn Dset enc p G (topSignRound2 hash e₁ search publicParam J i top b parts)
      (topSignRound2 hash e₂ search publicParam J i top b parts) := by
  unfold topSignRound2
  refine (LawEqOn.bind_right hG _ fun own _ => ?_).trans ((he none).bind_left _)
  refine LawEqOn.bind_right hG _ fun c _ => ?_
  split
  · exact LawEqOn.refl _
  refine LawEqOn.bind_right hG _ fun r _ => ?_
  rcases r with _ | ⟨_, x⟩
  · exact LawEqOn.refl _
  refine (ofFnInOrder_lawEq hG _ _ fun l => ?_).bind_left _
  split
  · exact (he (some (l, x[l]))).map _
  · exact LawEqOn.refl _

end Congr

variable {C : Committee} {D : Coalition C} {u : {n : KeyName C // Hidden D n} → Seed} {w : SeedPriv C}
  {enc : TopX C D → HashInput}

/-- An answer of a top session with two evaluators that have equal laws in each context at the
top points of its top key, from each state with the keys of the dealer. -/
theorem topFlagAnswerOver_lawEq {G : DeriveState {x // TopMatched D x} → Prop}
    (hG : RunConsistent (topDset D w) enc (TopMatched D) G)
    (e₁ e₂ : Tsig.SignerState C → C.Party → C.Quorum → Fin (2 ^ LAYER_HEIGHT) →
      Tsig.BottomTree → Tsig.Point → OracleComp (DeriveOverSpec (TopX C D)) Digest)
    (he : ∀ st, KeysPlaced D u w st → ∀ i J, i ∉ D.1 → i ∈ J.1 → ∀ b tree c,
      LawEqOn (topDset D w) enc (TopMatched D) G (e₁ st i J b tree (padPoint b c))
        (e₂ st i J b tree (padPoint b c)))
    (search : Tsig.SignerState C → Fin (2 ^ LAYER_HEIGHT) → Tsig.BottomTree → Digest →
      OracleComp (DeriveOverSpec (TopX C D)) (Option (Randomizer × Vector (Fin CHAIN_LENGTH) V)))
    (top : GenTree) (st : Tsig.SignerState C) (hst : KeysPlaced D u w st) (request : TopRequest C) :
    LawEqOn (topDset D w) enc (TopMatched D) G
      (topFlagAnswerOver (namedOver D u) D e₁ search top st request)
      (topFlagAnswerOver (namedOver D u) D e₂ search top st request) := by
  cases request with
  | round1 i J b =>
    simp only [topFlagAnswerOver, topAnswerWith]
    refine LawEqOn.map ?_ _
    split_ifs with h
    · exact LawEqOn.refl _
    have hi := (not_or.1 h).1
    have hiJ := not_not.1 (not_or.1 h).2
    refine LawEqOn.bind_right hG _ fun z hz => ?_
    have hz' : KeysPlaced D u w z.2 := (keysPlaced_iff_dealer (bottomOnce_dealer _ st _ z hz)).2 hst
    obtain ⟨tree, st'⟩ := z
    rcases tree with _ | tree
    · exact LawEqOn.refl _
    · exact (he st' hz' i J hi hiJ b tree none).bind_left _
  | round2 i J b parts =>
    simp only [topFlagAnswerOver]
    split_ifs with h
    · exact LawEqOn.refl _
    have hi := (not_or.1 h).1
    have hiJ := not_not.1 (not_or.1 h).2
    refine LawEqOn.bind_right hG _ fun z hz => ?_
    have hz' : KeysPlaced D u w z.2 := (keysPlaced_iff_dealer (bottomOnce_dealer _ st _ z hz)).2 hst
    obtain ⟨tree, st'⟩ := z
    rcases tree with _ | tree
    · exact LawEqOn.refl _
    refine LawEqOn.bind_right hG _ fun ρ _ => ?_
    refine (LawEqOn.bind_right hG _ fun bad _ => ?_).trans
      ((bindingEventOver_lawEq _ _ _ b (he st' hz' i J hi hiJ b tree) _ _ _ _ _ _).bind_left _)
    exact (topSignRound2_lawEq hG _ _ _ b (he st' hz' i J hi hiJ b tree) _ _ _ _ _ _).bind_left _

section Sim

variable {ι : Type} {hs : OracleSpec ι} (hash : Tsig.Hash C (OracleComp (unifSpec + hs)))
  (D : Coalition C) (forgerHash : QueryImpl (unifSpec + HashSpec) (OracleComp (unifSpec + hs)))

/-- An honest operator before the last returns its pad without reading the target. Only the last
honest quorum operator needs the target. -/
def simPart (pads : CellPadIndex C → Digest) (st : Tsig.SignerState C) (i : C.Party) (J : C.Quorum)
    (b : Fin (2 ^ LAYER_HEIGHT)) (tree : Tsig.BottomTree) (x : Tsig.Point) :
    OracleComp (unifSpec + hs) Digest :=
  match (honestSigners D J).getLast? with
  | some last => if i = last then idealTopPart hash D pads (dealerTarget hash) st i J b tree x
      else pure (pads (b, J, pointCell x, i))
  | none => idealTopPart hash D pads (dealerTarget hash) st i J b tree x

/-- `partsCallBodyOver` with the parts `simPart`. -/
def simCallBody (B : TopForger HashSpec C) :=
  flagCallBodyOver hash D forgerHash
    (fun dealer => do
      let top ← dealerTree hash dealer.publicParam dealer.seeds .top
      let pads ← (samplePads : OracleComp (unifSpec + hs) (CellPadIndex C → Digest))
      pure (top, pads))
    (fun pads => topFlagAnswerOver hash D (simPart hash D pads) (realTopSearch hash)) B

end Sim

/-- The simulated part reads the target only for the last honest operator. -/
private theorem idealTopPart_lawEq_simPart (hn : C.n ≤ 32) (hu : TopPlaceholders D w u)
    (pads : CellPadIndex C → Digest) (st : Tsig.SignerState C) (hst : KeysPlaced D u w st) (i : C.Party)
    (J : C.Quorum) (b : Fin (2 ^ LAYER_HEIGHT)) (tree : Tsig.BottomTree) (x : Tsig.Point) :
    LawEq (topDset D w) enc (TopMatched D)
      (idealTopPart (namedOver D u) D pads (dealerTarget (namedOver D u)) st i J b tree x)
      (simPart (namedOver D u) D pads st i J b tree x) := by
  unfold simPart
  split
  · next last hlast =>
    split_ifs with hi
    · exact LawEqOn.refl _
    · have e : idealTopPart (namedOver D u) D pads (dealerTarget (namedOver D u)) st i J b tree x =
          Tsig.F (namedOver D u) (mergePriv D w (placePriv D u)).term x >>= fun _ =>
            pure (pads (b, J, pointCell x, i)) := by
        simp only [idealTopPart, dealerTarget, topSimulatedPart, hlast, hi, ite_false, hst.1]
      rw [e]
      intro β k s _
      have h := deriveIdeal_F_drop (enc := enc) hn hu x
        (simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
          (k (pads (b, J, pointCell x, i))))) s
      simp only [world, bind_assoc, pure_bind, simulateQ_bind] at h ⊢
      exact h
  · exact LawEqOn.refl _

/-- One step of the forger with the simulated parts and with `simPart`. -/
private theorem callImplOver_lawEq_simPart (hn : C.n ≤ 32) (hu : TopPlaceholders D w u) (top : GenTree)
    (pads : CellPadIndex C → Digest)
    (t : ((unifSpec + HashSpec) + (Tsig.OperatorSpec C + TopSessionSpec C)).Domain)
    (f : List (unifSpec + HashSpec).Domain × Bool) (s : Tsig.SignerState C) (hs : KeysPlaced D u w s) :
    LawEq (topDset D w) enc (TopMatched D)
      (((callImplOver (namedOver D u) forgerOver
        (topFlagAnswerOver (namedOver D u) D (idealTopPart (namedOver D u) D pads (dealerTarget (namedOver D u)))
          (realTopSearch (namedOver D u)) top) t).run f).run s).run
      (((callImplOver (namedOver D u) forgerOver
        (topFlagAnswerOver (namedOver D u) D (simPart (namedOver D u) D pads)
          (realTopSearch (namedOver D u)) top) t).run f).run s).run := by
  rcases t with t | request | request
  · exact LawEqOn.refl _
  · exact LawEqOn.refl _
  · simp only [callImplOver, QueryImpl.add_apply_inr, StateT.run_mk]
    refine LawEqOn.bind_left ?_ _
    exact (topFlagAnswerOver_lawEq (u := u) (enc := enc) runClosed_true _ _
      (fun st hst i J _ _ b tree c => idealTopPart_lawEq_simPart hn hu pads st hst i J b tree _) _ top s hs
        request).map (·, ∅)

/-- **The simulated parts read the target only for the last honest operator.** So the flag body with
the simulated parts and the flag body with `simPart` have equal laws in each context. -/
private theorem partsCallBodyOver_lawEq_simCallBody (hn : C.n ≤ 32) (hu : TopPlaceholders D w u)
    (B : TopForger HashSpec C) (publicParam : BitVec 128) :
    LawEq (topDset D w) enc (TopMatched D)
      (partsCallBodyOver (namedOver D u) D forgerOver B publicParam (mergePriv D w (placePriv D u)).term
        (mergePriv D w (placePriv D u)).pair)
      (simCallBody (namedOver D u) D forgerOver B publicParam (mergePriv D w (placePriv D u)).term
        (mergePriv D w (placePriv D u)).pair) := by
  unfold partsCallBodyOver simCallBody flagCallBodyOver flagCallRunOver
  simp only [bind_assoc, pure_bind]
  refine LawEq.bind_right _ fun top _ => ?_
  refine LawEq.bind_right _ fun t _ => ?_
  refine LawEq.bind_right _ fun pads _ => ?_
  refine LawEqOn.bind_left ?_ _
  simp only [StateT.run_bind, WriterT.run_bind', run_lift_layers, bind_map_left]
  refine LawEq.bind_right _ fun y hy => ?_
  exact (lawEq_simulateQ_same _ _ runClosed_true (KeysPlaced D u w)
    (fun t' f s hs => callImplOver_lawEq_simPart (enc := enc) hn hu t pads t' f s hs)
    (fun t' f s hs => callImplOver_keysPlaced hn t _ _ t' f s hs) _ _ _
    ((namedOver_corruptCoalition _ ⟨rfl, rfl⟩).2 y hy)).map _

variable (D) in
/-- **The real parts and the pads have one law.** Within the quorum encoding limit, in the ideal
world from the start state, the flag body with the real parts of `Eval'` and the flag body with
`simPart` give one law of the win and of the log. This is the one-time pad of PRAWNS, proof of
Theorem 5.1, Game 2. -/
def SimPartsLaw (Th : HashInput → HashOutput) : Prop :=
  C.n ≤ 32 → ∀ (B : TopForger HashSpec C) (publicParam : BitVec 128) (w v : SeedPriv C)
    (u : {n : KeyName C // Hidden D n} → Seed), TopPlaceholders D w u → TopGood D w v →
    (fun z => (z.1.2.1, z.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w))
        (simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl
          (realCallBody (namedOver D u) D forgerOver B publicParam
            (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair)))).run
        ⟨baseCache Th, ∅, []⟩ =ᵈ
      (fun z => (z.1.2.1, z.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w))
        (simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl
          (simCallBody (namedOver D u) D forgerOver B publicParam
            (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair)))).run
        ⟨baseCache Th, ∅, []⟩

/-- `RealPartsLaw` from `SimPartsLaw`. -/
theorem realPartsLaw_of_simPartsLaw {Th : HashInput → HashOutput} (h : SimPartsLaw D Th) :
    RealPartsLaw D Th := by
  intro hn B publicParam w v u hu hg
  refine (h hn B publicParam w v u hu hg).trans ?_
  have e := (partsCallBodyOver_lawEq_simCallBody (enc := topEnc D v) hn hu B publicParam).symm _ pure
    ⟨baseCache Th, ∅, []⟩ trivial
  simp only [bind_pure] at e
  have e' := e.map fun p => (p.1.2.1, p.2)
  simp only [Functor.map_map] at e'
  exact e'

end ThresholdLeanXmss.Dkg.TreeGeneration.TopParts
