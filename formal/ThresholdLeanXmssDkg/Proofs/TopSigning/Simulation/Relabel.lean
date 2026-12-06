module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Simulation.DealerDraws

/-!
# The body of the real top game on the placeholders

The honest operators of `topForgeryGame` read the keys of the dealer only through the hash calls
(`topAnswerWith_relabelSigner`, `topRunOver_relabelSigner`).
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

variable {C : Committee} (σ : Seed → Seed)

section Answer

variable (hash : Tsig.Hash C (OracleComp (unifSpec + HashSpec))) (D : Coalition C)

private theorem realTopPart_relabelSigner (hzero : σ zeroSeed = zeroSeed) (st : Tsig.SignerState C) :
    realTopPart hash (relabelSigner σ st) = realTopPart (relabelTsig σ hash) st := by
  funext i J b tree x
  unfold realTopPart
  rw [show (relabelSigner σ st).dealer = relabelDealer σ st.dealer from rfl,
    keys_relabelDealer σ hzero]
  rfl

/-- The honest top search reads its relabelled keys only through the hash. -/
theorem realTopSearch_relabelSigner (st : Tsig.SignerState C) :
    realTopSearch hash (relabelSigner σ st) = realTopSearch (relabelTsig σ hash) st := rfl

/-- The honest operators of the top sessions on the state with the dealer after `σ` are the
operators with the hash calls after `σ`, when the parts and the search read the dealer the same
way. -/
private theorem topAnswerWith_relabelSigner
    (evalPart evalPart' : Tsig.SignerState C → C.Party → C.Quorum → Fin (2 ^ LAYER_HEIGHT) →
      Tsig.BottomTree → Tsig.Point → OracleComp (unifSpec + HashSpec) Digest)
    (search search' : Tsig.SignerState C → Fin (2 ^ LAYER_HEIGHT) → Tsig.BottomTree →
      Digest → OracleComp (unifSpec + HashSpec) (Option (Randomizer × Vector (Fin CHAIN_LENGTH) V)))
    (hpart : ∀ st, evalPart (relabelSigner σ st) = evalPart' st)
    (hsearch : ∀ st, search (relabelSigner σ st) = search' st)
    (top : GenTree) (st : Tsig.SignerState C) (request : TopRequest C) :
    topAnswerWith hash D evalPart search top (relabelSigner σ st) request =
      Prod.map id (relabelSigner σ) <$>
        topAnswerWith (relabelTsig σ hash) D evalPart' search' top st request := by
  cases request with
  | round1 i J b =>
    simp only [topAnswerWith]
    split_ifs
    · simp only [map_pure, Prod.map, id]
    · rw [bottomOnce_relabelSigner, bind_map_left]
      simp only [map_bind]
      refine bind_congr fun r => ?_
      rcases r with ⟨_ | tree, st'⟩
      · simp only [Prod.map, id, map_pure]
      · simp only [Prod.map, id, map_bind, map_pure, hpart]
  | round2 i J b parts =>
    simp only [topAnswerWith]
    split_ifs
    · simp only [map_pure, Prod.map, id]
    · rw [bottomOnce_relabelSigner, bind_map_left]
      simp only [map_bind]
      refine bind_congr fun r => ?_
      rcases r with ⟨_ | tree, st'⟩
      · simp only [Prod.map, id, map_pure]
      · simp only [Prod.map, id, map_bind, map_pure, hpart, hsearch]
        rfl

/-- The honest operators of `topForgeryGame` on the state with the dealer after `σ`. -/
private theorem realAnswer_relabelSigner (hzero : σ zeroSeed = zeroSeed) (top : GenTree)
    (st : Tsig.SignerState C) (request : TopRequest C) :
    topAnswerWith hash D (realTopPart hash) (realTopSearch hash) top (relabelSigner σ st) request =
      Prod.map id (relabelSigner σ) <$> topAnswerWith (relabelTsig σ hash) D
        (realTopPart (relabelTsig σ hash)) (realTopSearch (relabelTsig σ hash)) top st request :=
  topAnswerWith_relabelSigner σ hash D _ _ _ _ (realTopPart_relabelSigner σ hash hzero)
    (realTopSearch_relabelSigner σ hash) top st request

end Answer

section Run

variable (hash : Tsig.Hash C (OracleComp (unifSpec + HashSpec))) (D : Coalition C)
  (forgerHash : QueryImpl (unifSpec + HashSpec) (OracleComp (unifSpec + HashSpec)))

/-- The rest of `topGameOver` on the state with the dealer after `σ` is the rest with the hash
calls after `σ`, when `σ` fixes `zeroSeed` and the keys of the coalition, and the top tree and the
operators of the top sessions read the dealer the same way. -/
private theorem topRunOver_relabelSigner (hzero : σ zeroSeed = zeroSeed) {α : Type}
    (makeTop makeTop' : Tsig.Dealer C → OracleComp (unifSpec + HashSpec) (GenTree × α))
    (answer answer' : α → GenTree → Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (unifSpec + HashSpec) (TopSessionSpec C request × Tsig.SignerState C))
    (hmake : ∀ dealer, makeTop (relabelDealer σ dealer) = makeTop' dealer)
    (hanswer : ∀ values top st request, answer values top (relabelSigner σ st) request =
      Prod.map id (relabelSigner σ) <$> answer' values top st request)
    (B : TopForger HashSpec C) (out : Tsig.PublicOutput) (st : Tsig.SignerState C)
    (hfix : ∀ i ∈ D.1, relabelKeys σ (st.dealer.keys i) = st.dealer.keys i) :
    topRunOver hash D forgerHash makeTop answer B out (relabelSigner σ st) =
      topRunOver (relabelTsig σ hash) D forgerHash makeTop' answer' B out st := by
  unfold topRunOver
  rw [show (relabelSigner σ st).dealer = relabelDealer σ st.dealer from rfl, hmake]
  refine bind_congr fun topValues => ?_
  obtain ⟨top, values⟩ := topValues
  dsimp only
  let impl₁ := gameImplOver (relabelTsig σ hash) forgerHash (answer' values top)
  let impl₂ := gameImplOver hash forgerHash (answer values top)
  have hstep : ∀ t s, (impl₂ t).run (relabelSigner σ s) =
      Prod.map id (relabelSigner σ) <$> (impl₁ t).run s := by
    rintro (t | (request | request)) s
    · simp [impl₁, impl₂, gameImplOver]
    · exact staticOperators_relabelSigner σ hash hzero request s
    · simp [impl₁, impl₂, gameImplOver, hanswer]
      refine WriterT.ext _ _ ?_
      simp only [WriterT.run_map', liftM, monadLift, MonadLift.monadLift, WriterT.run_mk,
        Functor.map_map]
      rfl
  have hkey : ((do
        let coalition ← corruptCoalition hash D
        simulateQ impl₂ (B.main ⟨out.publicKey, top, coalition⟩) : GameM HashSpec C Tsig.Forgery).run
          (relabelSigner σ st)).run =
      (fun p => ((p.1.1, relabelSigner σ p.1.2), p.2)) <$> ((do
        let coalition ← corruptCoalition (relabelTsig σ hash) D
        simulateQ impl₁ (B.main ⟨out.publicKey, top, coalition⟩) : GameM HashSpec C Tsig.Forgery).run
          st).run := by
    rw [corruptCoalition_relabelTsig]
    simp only [StateT.run_bind, WriterT.run_bind']
    rw [run_corruptCoalition_relabelSigner σ hash D hzero st hfix, bind_map_left]
    simp only [map_bind]
    refine bind_congr fun p => ?_
    rw [run_simulateQ_map_state impl₁ impl₂ (relabelSigner σ) hstep]
    simp only [WriterT.run_map', Functor.map_map]
    rfl
  simp only [impl₁, impl₂] at hkey
  rw [hkey, bind_map_left]
  refine bind_congr fun p => ?_
  rw [checkForgery_relabelSigner]

end Run

section Place

variable {D : Coalition C} {u : {n : KeyName C // Hidden D n} → Seed} {w : SeedPriv C}
  (v : SeedPriv C)

/-- **The real top game on the placeholders.** The body of `topForgeryGame` on the merged keys is
the body on the placeholders with the hash calls after the map of the placeholders. -/
private theorem forgeryBodyOver_placePriv (hu : TopPlaceholders D w u)
    (forgerHash : QueryImpl (unifSpec + HashSpec) (OracleComp (unifSpec + HashSpec)))
    (B : TopForger HashSpec C) (publicParam : BitVec 128) :
    forgeryBodyOver (Tsig.romHash C) D forgerHash B publicParam (mergePriv D w v).term
        (mergePriv D w v).pair =
      forgeryBodyOver (relabelTsig (topPlaceMap D u v) (Tsig.romHash C)) D forgerHash B publicParam
        (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair := by
  unfold forgeryBodyOver topBodyOver
  rw [← topTree_placePriv v hu]
  refine bind_congr fun top => ?_
  let placeDealer : Tsig.Dealer C := ⟨Tsig.lanes2 publicParam, (mergePriv D w (placePriv D u)).term,
    (mergePriv D w (placePriv D u)).pair, top⟩
  have hstate : (⟨⟨Tsig.lanes2 publicParam, (mergePriv D w v).term, (mergePriv D w v).pair, top⟩, ∅,
      fun _ => none, fun _ => none⟩ : Tsig.SignerState C) =
      relabelSigner (topPlaceMap D u v) ⟨placeDealer, ∅, fun _ => none, fun _ => none⟩ := by
    simp only [relabelSigner, placeDealer, relabelDealer_placePriv v hu]
  have hzero : topPlaceMap D u v zeroSeed = zeroSeed := topPlaceMap_of_forall_ne D u v hu.2.2
  have hfix : ∀ i ∈ D.1, relabelKeys (topPlaceMap D u v) (placeDealer.keys i) = placeDealer.keys i :=
    fun i hi => relabelKeys_placePriv_of_mem v hu (Tsig.lanes2 publicParam) top hi
  rw [hstate]
  exact topRunOver_relabelSigner (topPlaceMap D u v) (Tsig.romHash C) D forgerHash hzero _ _ _ _
    (fun dealer => rfl)
    (fun _ top st request => realAnswer_relabelSigner (topPlaceMap D u v) (Tsig.romHash C) D hzero
      top st request) B _ ⟨placeDealer, ∅, fun _ => none, fun _ => none⟩ hfix

/-- **The real run of the named body of `topForgeryGame`.** The body of `topForgeryGame` on the
merged keys in the random oracle is the real run of the named body on the placeholders under the
private values `v`. -/
private theorem run_forgeryBodyOver_mergePriv (hu : TopPlaceholders D w u) (B : TopForger HashSpec C)
    (publicParam : BitVec 128) (cache : HashSpec.QueryCache) :
    (simulateQ HashSpec.romImpl (forgeryBodyOver (Tsig.romHash C) D
        (fun t => liftM ((unifSpec + HashSpec).query t)) B publicParam (mergePriv D w v).term
        (mergePriv D w v).pair)).run' cache =
      (simulateQ (deriveRealImpl (topEnc D v)) (simulateQ deriveOverImpl
        (forgeryBodyOver (namedOver D u) D forgerOver B publicParam
          (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair))).run' cache := by
  rw [forgeryBodyOver_placePriv v hu, ← namedForgeryBody_eq, simulateQ_romImpl_deriveNamedImpl]

end Place

section Lift

open EthLib.Cryptography.SufCma (runIn)

variable (D : Coalition C) (hn : C.n ≤ 32)

/-- **The lift of `topForgeryGame`.** The real top game is the draw of the parameter, of the
open values of one draw and of the hidden values of an independent draw, and the real run of the
named body on a table of placeholders of the open values, within the quorum encoding limit. -/
theorem prEvent_topForgeryGame_named (B : TopForger HashSpec C) (cache : HashSpec.QueryCache)
    (E : Bool → Prop) :
    Pr{let z ← runIn (lazyFrom cache) (topForgeryGame (Tsig.romHash C) D B)}[E z] =
      Pr{let z ← ($ᵗ BitVec 128 >>= fun publicParam => samplePriv (C := C) >>= fun w =>
        samplePriv (C := C) >>= fun v =>
          (simulateQ (deriveRealImpl (topEnc D v)) (simulateQ deriveOverImpl
            (forgeryBodyOver (namedOver D (Classical.choose (exists_topPlaceholders D hn w))) D
              forgerOver B publicParam
              (mergePriv D w (placePriv D (Classical.choose (exists_topPlaceholders D hn w)))).term
              (mergePriv D w (placePriv D (Classical.choose (exists_topPlaceholders D hn w)))).pair))).run'
            cache)}[E z] := by
  rw [prEvent_split_of_eq_body D _ _ (topForgeryGame_eq_body (Tsig.romHash C) D B) cache E]
  have h : ∀ publicParam w v, (simulateQ HashSpec.romImpl (forgeryBodyOver (Tsig.romHash C) D
      (fun t => liftM ((unifSpec + HashSpec).query t)) B publicParam (mergePriv D w v).term
      (mergePriv D w v).pair)).run' cache =
      (simulateQ (deriveRealImpl (topEnc D v)) (simulateQ deriveOverImpl
        (forgeryBodyOver (namedOver D (Classical.choose (exists_topPlaceholders D hn w))) D
          forgerOver B publicParam
          (mergePriv D w (placePriv D (Classical.choose (exists_topPlaceholders D hn w)))).term
          (mergePriv D w (placePriv D (Classical.choose (exists_topPlaceholders D hn w)))).pair))).run'
        cache :=
    fun publicParam w v =>
      run_forgeryBodyOver_mergePriv v (Classical.choose_spec (exists_topPlaceholders D hn w)) B
        publicParam cache
  simp only [h]

end Lift

end ThresholdLeanXmss.Dkg.TreeGeneration
