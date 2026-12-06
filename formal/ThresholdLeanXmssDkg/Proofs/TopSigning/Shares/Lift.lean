module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Shares.Law
public import ThresholdLeanXmssDkg.Proofs.TopSigning.Rows.PaddedSwap

/-!
# The forgery body is the flag body with the real parts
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

section Body

variable {ι : Type} {hs : OracleSpec ι} (hash : Tsig.Hash C (OracleComp (unifSpec + hs)))
  (D : Coalition C) (forgerHash : QueryImpl (unifSpec + HashSpec) (OracleComp (unifSpec + hs)))

/-- `partsCallBodyOver` with the real parts of `Eval'` in the place of the simulated parts. -/
def realCallBody (B : TopForger HashSpec C) :=
  flagCallBodyOver hash D forgerHash
    (fun dealer => do
      let top ← dealerTree hash dealer.publicParam dealer.seeds .top
      let pads ← (samplePads : OracleComp (unifSpec + hs) (CellPadIndex C → Digest))
      pure (top, pads))
    (fun _ => topFlagAnswerOver hash D (realTopPart hash) (realTopSearch hash)) B

end Body

variable {D : Coalition C} {u : {n : KeyName C // Hidden D n} → Seed} {w : SeedPriv C}
  {enc : TopX C D → HashInput}

/-- An answer of a top session with its flag keeps the dealer of the state. -/
private theorem topFlagAnswerOver_dealer
    (evalPart : Tsig.SignerState C → C.Party → C.Quorum → Fin (2 ^ LAYER_HEIGHT) →
      Tsig.BottomTree → Tsig.Point → OracleComp (DeriveOverSpec (TopX C D)) Digest)
    (search : Tsig.SignerState C → Fin (2 ^ LAYER_HEIGHT) → Tsig.BottomTree → Digest →
      OracleComp (DeriveOverSpec (TopX C D)) (Option (Randomizer × Vector (Fin CHAIN_LENGTH) V)))
    (top : GenTree) (st : Tsig.SignerState C) (request : TopRequest C) :
    ∀ z ∈ support (topFlagAnswerOver (namedOver D u) D evalPart search top st request),
      z.2.dealer = st.dealer := by
  intro z hz
  cases request with
  | round1 i J b =>
    simp only [topFlagAnswerOver, support_map, Set.mem_image] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact topAnswerWith_dealer evalPart search top st _ y hy
  | round2 i J b parts =>
    simp only [topFlagAnswerOver] at hz
    split_ifs at hz
    · rw [support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
    · rw [mem_support_bind_iff] at hz
      obtain ⟨⟨tree, s⟩, hy, hz⟩ := hz
      have hdy := bottomOnce_dealer _ st _ _ hy
      rcases tree with _ | tree
      · rw [support_pure, Set.mem_singleton_iff] at hz
        rw [hz]
        exact hdy
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨_, -, _, -, _, -, rfl⟩ := hz
        exact hdy

/-- One step of the forger in the flag run with the real parts is the step of the forgery run,
with equal laws in each context, after the list of the calls and the flag are forgotten. -/
private theorem callImplOver_lawEq_gameImplOver (hn : C.n ≤ 32) (hu : TopPlaceholders D w u) (top : GenTree)
    (t : ((unifSpec + HashSpec) + (Tsig.OperatorSpec C + TopSessionSpec C)).Domain)
    (f : List (unifSpec + HashSpec).Domain × Bool) (s : Tsig.SignerState C) (hs : KeysPlaced D u w s) :
    LawEq (topDset D w) enc (TopMatched D)
      ((fun z => ((z.1.1.1, z.1.2), z.2)) <$> (((callImplOver (namedOver D u) forgerOver
        (topFlagAnswerOver (namedOver D u) D (realTopPart (namedOver D u)) (realTopSearch (namedOver D u))
          top) t).run f).run s).run)
      ((gameImplOver (namedOver D u) forgerOver
        (topAnswerWith (namedOver D u) D (realTopPart (namedOver D u)) (realTopSearch (namedOver D u))
          top) t).run s).run := by
  rcases t with t | request | request
  · refine LawEqOn.of_eq ?_
    simp [callImplOver, gameImplOver, StateT.run_monadLift]
  · refine LawEqOn.of_eq ?_
    rw [show (((callImplOver (namedOver D u) forgerOver
        (topFlagAnswerOver (namedOver D u) D (realTopPart (namedOver D u)) (realTopSearch (namedOver D u))
          top) (.inr (.inl request))).run f).run s).run =
        (((StateT.lift (staticOperators (namedOver D u) request) :
          StateT (List (unifSpec + HashSpec).Domain × Bool) (GameM _ C) _).run f).run s).run from rfl,
      run_lift_layers]
    simp only [Functor.map_map]
    exact (id_map _).trans rfl
  · have e₂ : (((callImplOver (namedOver D u) forgerOver
        (topFlagAnswerOver (namedOver D u) D (realTopPart (namedOver D u)) (realTopSearch (namedOver D u))
          top) (.inr (.inr request))).run f).run s).run =
        (fun r => (((r.1.1, (f.1, f.2 || r.1.2)), r.2), ∅)) <$>
          topFlagAnswerOver (namedOver D u) D (realTopPart (namedOver D u)) (realTopSearch (namedOver D u))
            top s request := by
      simp [callImplOver]
    have e₁ : ((gameImplOver (namedOver D u) forgerOver
        (topAnswerWith (namedOver D u) D (realTopPart (namedOver D u)) (realTopSearch (namedOver D u))
          top) (.inr (.inr request))).run s).run =
        (fun r => (r, ∅)) <$>
          topAnswerWith (namedOver D u) D (realTopPart (namedOver D u)) (realTopSearch (namedOver D u))
            top s request := by
      simp [gameImplOver]
    rw [e₂, e₁, Functor.map_map]
    intro β k s' _
    have h := deriveIdeal_flagAnswer_drop (enc := enc) hn hu s hs.1 hs.2 top request
      (fun y => simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl (k (y, ∅)))) s'
    simp only [world, simulateQ_bind, bind_map_left] at h ⊢
    exact h

/-- The steps of the forger in a flag run keep the keys of the dealer. -/
theorem callImplOver_keysPlaced (hn : C.n ≤ 32) (top : GenTree)
    (evalPart : Tsig.SignerState C → C.Party → C.Quorum → Fin (2 ^ LAYER_HEIGHT) →
      Tsig.BottomTree → Tsig.Point → OracleComp (DeriveOverSpec (TopX C D)) Digest)
    (search : Tsig.SignerState C → Fin (2 ^ LAYER_HEIGHT) → Tsig.BottomTree → Digest →
      OracleComp (DeriveOverSpec (TopX C D)) (Option (Randomizer × Vector (Fin CHAIN_LENGTH) V)))
    (t : ((unifSpec + HashSpec) + (Tsig.OperatorSpec C + TopSessionSpec C)).Domain)
    (f : List (unifSpec + HashSpec).Domain × Bool) (s : Tsig.SignerState C) (hs : KeysPlaced D u w s) :
    ∀ z ∈ support (((callImplOver (namedOver D u) forgerOver
        (topFlagAnswerOver (namedOver D u) D evalPart search top) t).run f).run s).run,
      KeysPlaced D u w z.1.2 := by
  intro z hz
  rcases t with t | request | request
  · have e : (((callImplOver (namedOver D u) forgerOver
        (topFlagAnswerOver (namedOver D u) D evalPart search top) (.inl t)).run f).run s).run =
        (fun a => (((a, (t :: f.1, f.2)), s), ∅)) <$> forgerOver (X := TopX C D) t := by
      simp [callImplOver, StateT.run_monadLift]
    rw [e, support_map] at hz
    obtain ⟨a, -, rfl⟩ := hz
    exact hs
  · rw [show (((callImplOver (namedOver D u) forgerOver
        (topFlagAnswerOver (namedOver D u) D evalPart search top) (.inr (.inl request))).run f).run s).run =
        (((StateT.lift (staticOperators (namedOver D u) request) :
          StateT (List (unifSpec + HashSpec).Domain × Bool) (GameM _ C) _).run f).run s).run from rfl,
      run_lift_layers, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact (namedOver_staticOperators hn request s hs).2 y hy
  · have e : (((callImplOver (namedOver D u) forgerOver
        (topFlagAnswerOver (namedOver D u) D evalPart search top) (.inr (.inr request))).run f).run s).run =
        (fun r => (((r.1.1, (f.1, f.2 || r.1.2)), r.2), ∅)) <$>
          topFlagAnswerOver (namedOver D u) D evalPart search top s request := by
      simp [callImplOver]
    rw [e, support_map] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    exact (keysPlaced_iff_dealer (topFlagAnswerOver_dealer _ _ top s request r hr)).2 hs

private theorem topRunOver_lawEq_flagCallRunOver (hn : C.n ≤ 32) (hu : TopPlaceholders D w u)
    (B : TopForger HashSpec C) (out : Tsig.PublicOutput) (st : Tsig.SignerState C) (hst : KeysPlaced D u w st) :
    LawEq (topDset D w) enc (TopMatched D)
      (topRunOver (namedOver D u) D forgerOver
        (fun dealer => (·, ()) <$> dealerTree (namedOver D u) dealer.publicParam dealer.seeds .top)
        (fun _ => topAnswerWith (namedOver D u) D (realTopPart (namedOver D u)) (realTopSearch (namedOver D u)))
        B out st)
      ((fun r => r.1) <$> flagCallRunOver (namedOver D u) D forgerOver
        (fun dealer => do
          let top ← dealerTree (namedOver D u) dealer.publicParam dealer.seeds .top
          let pads ← (samplePads : OracleComp (DeriveOverSpec (TopX C D)) (CellPadIndex C → Digest))
          pure (top, pads))
        (fun _ => topFlagAnswerOver (namedOver D u) D (realTopPart (namedOver D u))
          (realTopSearch (namedOver D u))) B out st) := by
  unfold topRunOver flagCallRunOver
  simp only [map_bind, bind_map_left, bind_assoc, pure_bind, map_pure, bind_pure]
  refine LawEq.bind_right _ fun top _ => ?_
  -- the pads are not used
  refine LawEqOn.trans ?_ (LawEqOn.drop_keep _ _ fun s z hz => ?_).symm
  swap
  · simp only [world, samplePads, simulateQ_map, restrictOver_liftM, StateT.run_map, support_map,
      Set.mem_image] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact deriveIdeal_liftM_keeps _ s y hy
  have key : LawEq (topDset D w) enc (TopMatched D)
      ((fun z => ((z.1.1.1, z.1.2), z.2)) <$> (((do
          let coalition ← StateT.lift (corruptCoalition (namedOver D u) D)
          simulateQ (callImplOver (namedOver D u) forgerOver
              (topFlagAnswerOver (namedOver D u) D (realTopPart (namedOver D u)) (realTopSearch (namedOver D u))
                top))
            (B.main { publicKey := out.publicKey, top := top, coalition := coalition }) :
          CallOverM _ C Tsig.Forgery).run ([], false)).run st).run)
      (((do
          let coalition ← corruptCoalition (namedOver D u) D
          simulateQ (gameImplOver (namedOver D u) forgerOver
              (topAnswerWith (namedOver D u) D (realTopPart (namedOver D u)) (realTopSearch (namedOver D u))
                top))
            (B.main { publicKey := out.publicKey, top := top, coalition := coalition }) :
          GameM _ C Tsig.Forgery).run st).run) := by
    simp only [StateT.run_bind, WriterT.run_bind', run_lift_layers, map_bind, bind_map_left]
    refine LawEq.bind_right _ fun y hy => ?_
    have h := (lawEq_simulateQ_layers (enc := enc) _ _ runClosed_true (KeysPlaced D u w)
      (fun t f s hs => callImplOver_lawEq_gameImplOver (enc := enc) hn hu top t f s hs)
      (fun t f s hs => callImplOver_keysPlaced hn top _ _ t f s hs)
      (B.main { publicKey := out.publicKey, top := top, coalition := y.1.1 }) ([], false) y.1.2
      ((namedOver_corruptCoalition st hst).2 y hy)).map (Prod.map id (y.2 ++ ·))
    simp only [Functor.map_map] at h ⊢
    exact h
  refine LawEqOn.trans ((key.symm).bind_left _) (LawEqOn.of_eq ?_)
  rw [bind_map_left]

/-- **The forgery body is the flag body with the real parts.** In the ideal world on the matched
cells, the two have equal laws of the win and of the log in each context. -/
theorem forgeryBodyOver_lawEq_realCallBody (hn : C.n ≤ 32) (hu : TopPlaceholders D w u)
    (B : TopForger HashSpec C) (publicParam : BitVec 128) :
    LawEq (topDset D w) enc (TopMatched D)
      (forgeryBodyOver (namedOver D u) D forgerOver B publicParam (mergePriv D w (placePriv D u)).term
        (mergePriv D w (placePriv D u)).pair)
      ((fun r => r.2.1) <$> realCallBody (namedOver D u) D forgerOver B publicParam
        (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair) := by
  unfold forgeryBodyOver topBodyOver realCallBody flagCallBodyOver
  rw [map_bind]
  refine LawEq.bind_right _ fun top _ => ?_
  refine (topRunOver_lawEq_flagCallRunOver hn hu B _ _ ⟨rfl, rfl⟩).trans (LawEqOn.of_eq ?_)
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]

end ThresholdLeanXmss.Dkg.TreeGeneration.TopParts
