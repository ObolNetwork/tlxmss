module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Simulation.HybridPlace

/-!
# Relabelling dealer keys in signing requests

A relabelling that fixes the zero seed commutes with ordinary and top requests and maps the keys
returned by corruption.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss

variable {C : Committee} (σ : Seed → Seed)

/-- The dealer after the map `σ` of each seed and each pair key. -/
def relabelDealer (dealer : Tsig.Dealer C) : Tsig.Dealer C :=
  { dealer with seeds := fun T => σ (dealer.seeds T), pairKeys := fun p => σ (dealer.pairKeys p) }

/-- The state of the operators after the map `σ` of the keys of the dealer. -/
def relabelSigner (st : Tsig.SignerState C) : Tsig.SignerState C :=
  { st with dealer := relabelDealer σ st.dealer }

/-- The answer of a request after the map `σ` of the keys that a corruption gives. -/
private def relabelAnswer : (request : Tsig.Request C) → Tsig.OperatorSpec C request →
    Tsig.OperatorSpec C request
  | .corrupt _ => Option.map (relabelKeys σ)
  | .tree _ => id
  | .round1 .. => id
  | .round2 .. => id

/-- A map that fixes the zero seed commutes with selecting an operator's dealer keys. -/
theorem keys_relabelDealer (hzero : σ zeroSeed = zeroSeed) (dealer : Tsig.Dealer C) (i : C.Party) :
    (relabelDealer σ dealer).keys i = relabelKeys σ (dealer.keys i) := by
  simp only [Tsig.Dealer.keys, relabelDealer, relabelKeys, Tsig.Keys.mk.injEq, true_and]
  refine ⟨funext fun T => ?_, funext fun j => ?_⟩
  · split_ifs
    · rfl
    · exact hzero.symm
  · split_ifs
    · exact hzero.symm
    · rfl

variable {m : Type → Type} [Monad m] [LawfulMonad m] (hash : Tsig.Hash C m)

/-- Reading a cached bottom tree commutes with relabelling the keys and resulting operator
state. -/
theorem bottomOnce_relabelSigner (st : Tsig.SignerState C) (b : Fin (2 ^ Constants.LAYER_HEIGHT)) :
    Tsig.bottomOnce hash (relabelSigner σ st) b =
      Prod.map id (relabelSigner σ) <$> Tsig.bottomOnce (relabelTsig σ hash) st b := by
  unfold Tsig.bottomOnce
  cases h : st.trees b with
  | some tree =>
    have h' : (relabelSigner σ st).trees b = some tree := h
    simp only [h', map_pure, Prod.map]
    rfl
  | none =>
    have h' : (relabelSigner σ st).trees b = none := h
    simp only [h', map_bind, map_pure, Prod.map]
    rfl

/-- If the key map fixes the zero seed, ordinary answers commute with it after relabelling the
state and corruption response. -/
private theorem answer_relabelSigner (hzero : σ zeroSeed = zeroSeed) (st : Tsig.SignerState C)
    (request : Tsig.Request C) :
    Tsig.answer hash (relabelSigner σ st) request =
      (fun r => (relabelAnswer σ request r.1, relabelSigner σ r.2)) <$>
        Tsig.answer (relabelTsig σ hash) st request := by
  cases request with
  | corrupt i =>
    simp only [Tsig.answer]
    by_cases h : C.t - 1 < (insert i st.corrupt).card
    · have h' : C.t - 1 < (insert i (relabelSigner σ st).corrupt).card := h
      simp only [h, h', ↓reduceIte, map_pure]
      rfl
    · have h' : ¬ C.t - 1 < (insert i (relabelSigner σ st).corrupt).card := h
      simp only [h, h', ↓reduceIte, map_pure, relabelAnswer, Option.map_some]
      rw [show (relabelSigner σ st).dealer = relabelDealer σ st.dealer from rfl,
        keys_relabelDealer σ hzero]
      rfl
  | tree b =>
    simp only [Tsig.answer]
    rw [bottomOnce_relabelSigner, bind_map_left, map_bind]
    refine bind_congr fun r => ?_
    rcases r with ⟨_ | tree, st'⟩
    · simp only [Prod.map, id, map_pure, relabelAnswer]
    · simp only [Prod.map, id, map_bind, map_pure, relabelAnswer]
      rfl
  | round1 i J leafIndex message =>
    simp only [Tsig.answer]
    by_cases h : i ∈ st.corrupt ∨ i ∉ J.1 ∨ (st.bound leafIndex).any (· ≠ message)
    · have h' : i ∈ (relabelSigner σ st).corrupt ∨ i ∉ J.1 ∨
          ((relabelSigner σ st).bound leafIndex).any (· ≠ message) := h
      simp only [h, h', ↓reduceIte, map_pure]
      rfl
    · have h' : ¬ (i ∈ (relabelSigner σ st).corrupt ∨ i ∉ J.1 ∨
          ((relabelSigner σ st).bound leafIndex).any (· ≠ message)) := h
      simp only [h, h', ↓reduceIte, map_bind, map_pure, relabelAnswer, id]
      rw [show (relabelSigner σ st).dealer = relabelDealer σ st.dealer from rfl,
        keys_relabelDealer σ hzero]
      rfl
  | round2 i J leafIndex message parts =>
    simp only [Tsig.answer]
    by_cases h : i ∈ st.corrupt ∨ i ∉ J.1 ∨ st.bound leafIndex ≠ some message
    · have h' : i ∈ (relabelSigner σ st).corrupt ∨ i ∉ J.1 ∨
          (relabelSigner σ st).bound leafIndex ≠ some message := h
      simp only [h, h', ↓reduceIte, map_pure]
      rfl
    · have h' : ¬ (i ∈ (relabelSigner σ st).corrupt ∨ i ∉ J.1 ∨
          (relabelSigner σ st).bound leafIndex ≠ some message) := h
      simp only [h, h', ↓reduceIte]
      rw [bottomOnce_relabelSigner, bind_map_left, map_bind]
      refine bind_congr fun r => ?_
      rcases r with ⟨_ | tree, st'⟩
      · simp only [Prod.map, id, map_pure, relabelAnswer]
      · simp only [Prod.map, id, map_bind, map_pure, relabelAnswer]
        rw [show (relabelSigner σ st').dealer = relabelDealer σ st'.dealer from rfl,
          keys_relabelDealer σ hzero]
        rfl

omit [Monad m] [LawfulMonad m] in
/-- Two simulations whose steps agree after a map of the state agree after the map. -/
theorem run_simulateQ_map_state {ι : Type} {spec : OracleSpec ι} {n : Type → Type} [Monad n]
    [LawfulMonad n] {S₁ S₂ : Type} (impl₁ : QueryImpl spec (StateT S₁ n))
    (impl₂ : QueryImpl spec (StateT S₂ n)) (f : S₁ → S₂)
    (h : ∀ t s, (impl₂ t).run (f s) = Prod.map id f <$> (impl₁ t).run s) {α : Type}
    (oa : OracleComp spec α) (s : S₁) :
    (simulateQ impl₂ oa).run (f s) = Prod.map id f <$> (simulateQ impl₁ oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind t oa ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind, map_bind]
      rw [h t s, bind_map_left]
      exact bind_congr fun x => ih x.1 x.2

omit [Monad m] [LawfulMonad m] in
/-- The static operators on the state with the dealer after `σ` are the static operators with the
hash calls after `σ`. -/
theorem staticOperators_relabelSigner {ι : Type} {hs : OracleSpec ι}
    (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) (hzero : σ zeroSeed = zeroSeed)
    (request : Tsig.Request C) (st : Tsig.SignerState C) :
    (staticOperators hash request).run (relabelSigner σ st) =
      Prod.map id (relabelSigner σ) <$> (staticOperators (relabelTsig σ hash) request).run st := by
  cases request with
  | corrupt i => simp only [staticOperators]; rfl
  | tree b =>
    simp only [staticOperators, Tsig.operatorOracle, Tsig.scheme, StateT.run_mk,
      answer_relabelSigner σ hash hzero]
    refine WriterT.ext _ _ ?_
    simp only [WriterT.run_mk, WriterT.run_map', Functor.map_map]
    rfl
  | round1 i J leafIndex message =>
    simp only [staticOperators, Tsig.operatorOracle, Tsig.scheme, StateT.run_mk,
      answer_relabelSigner σ hash hzero]
    refine WriterT.ext _ _ ?_
    simp only [WriterT.run_mk, WriterT.run_map', Functor.map_map]
    rfl
  | round2 i J leafIndex message parts =>
    simp only [staticOperators, Tsig.operatorOracle, Tsig.scheme, StateT.run_mk,
      answer_relabelSigner σ hash hzero]
    refine WriterT.ext _ _ ?_
    simp only [WriterT.run_mk, WriterT.run_map', Functor.map_map]
    rfl

/-- A map that fixes the zero seed commutes with collecting the coalition keys. -/
theorem coalitionKeys_relabelDealer (hzero : σ zeroSeed = zeroSeed) (D : Coalition C)
    (dealer : Tsig.Dealer C) :
    coalitionKeys D (relabelDealer σ dealer) = fun i => (coalitionKeys D dealer i).map (relabelKeys σ) := by
  funext i
  unfold coalitionKeys
  split_ifs
  · rw [Option.map_some, keys_relabelDealer σ hzero]
  · rfl

omit [LawfulMonad m] in
private theorem coalitionParts_relabelTsig (D : Coalition C) (corrupt : C.Party → Option (Tsig.Keys C))
    (J : C.Quorum) (root : Digest) (x : Tsig.Point) :
    coalitionParts (relabelTsig σ hash) D corrupt J root x =
      coalitionParts hash D (fun j => (corrupt j).map (relabelKeys σ)) J root x := by
  unfold coalitionParts
  congr 1
  funext j
  dsimp only
  cases corrupt j <;> rfl

omit [LawfulMonad m] in
/-- Relabelling the hash keys of a simulated part equals relabelling the available coalition
keys. -/
theorem topSimulatedPart_relabelTsig (D : Coalition C) (corrupt : C.Party → Option (Tsig.Keys C))
    (J : C.Quorum) (root : Digest) (pad : C.Party → Digest) (target : Digest) (i : C.Party)
    (x : Tsig.Point) :
    topSimulatedPart (relabelTsig σ hash) D corrupt J root pad target i x =
      topSimulatedPart hash D (fun j => (corrupt j).map (relabelKeys σ)) J root pad target i x := by
  simp only [topSimulatedPart, coalitionParts_relabelTsig]

section TopSessions

variable {ι : Type} {hs : OracleSpec ι} (hash : Tsig.Hash C (OracleComp (unifSpec + hs)))
  (D : Coalition C)

private theorem signatureTarget_relabelSigner (top : GenTree) (st : Tsig.SignerState C) :
    signatureTarget hash top (relabelSigner σ st) = signatureTarget (relabelTsig σ hash) top st := by
  funext b tree x
  cases x <;> rfl

private theorem idealTopPart_relabelSigner (hzero : σ zeroSeed = zeroSeed) (pads : CellPadIndex C → Digest)
    (top : GenTree) (st : Tsig.SignerState C) :
    idealTopPart hash D pads (signatureTarget hash top) (relabelSigner σ st) =
      idealTopPart (relabelTsig σ hash) D pads (signatureTarget (relabelTsig σ hash) top) st := by
  funext i J b tree x
  simp only [idealTopPart, signatureTarget_relabelSigner, topSimulatedPart_relabelTsig]
  rw [show (relabelSigner σ st).dealer = relabelDealer σ st.dealer from rfl,
    coalitionKeys_relabelDealer σ hzero]

/-- The dealer search reads its relabelled keys only through the hash. -/
theorem dealerSearch_relabelSigner (st : Tsig.SignerState C) :
    dealerSearch hash (relabelSigner σ st) = dealerSearch (relabelTsig σ hash) st := rfl

end TopSessions

section FlagAnswer

open EthLib.Cryptography.HashSig (HashSpec)

variable (hash : Tsig.Hash C (OracleComp (unifSpec + HashSpec))) (D : Coalition C)

/-- The operators of the top sessions of Game 4 on the state with the dealer after `σ` are the
operators with the hash calls after `σ`, when the parts and the search read the dealer the same
way. -/
theorem topFlagAnswerWith_relabelSigner
    (evalPart evalPart' : Tsig.SignerState C → C.Party → C.Quorum → Fin (2 ^ Constants.LAYER_HEIGHT) →
      Tsig.BottomTree → Tsig.Point → OracleComp (unifSpec + HashSpec) Digest)
    (search search' : Tsig.SignerState C → Fin (2 ^ Constants.LAYER_HEIGHT) → Tsig.BottomTree →
      Digest → OracleComp (unifSpec + HashSpec)
        (Option (Randomizer × Vector (Fin Constants.CHAIN_LENGTH) Constants.V)))
    (hpart : ∀ st, evalPart (relabelSigner σ st) = evalPart' st)
    (hsearch : ∀ st, search (relabelSigner σ st) = search' st)
    (top : GenTree) (st : Tsig.SignerState C) (request : TopRequest C) :
    topFlagAnswerWith hash D evalPart search top (relabelSigner σ st) request =
      Prod.map id (relabelSigner σ) <$>
        topFlagAnswerWith (relabelTsig σ hash) D evalPart' search' top st request := by
  cases request with
  | round1 i J b =>
    simp only [topFlagAnswerWith, topAnswerWith]
    split_ifs
    · simp only [map_pure, Prod.map, id]
    · rw [bottomOnce_relabelSigner, bind_map_left]
      simp only [map_bind, Functor.map_map]
      refine bind_congr fun r => ?_
      rcases r with ⟨_ | tree, st'⟩
      · simp only [Prod.map, id, map_pure]
      · simp only [Prod.map, id, map_bind, map_pure, hpart]
  | round2 i J b parts =>
    simp only [topFlagAnswerWith]
    split_ifs
    · simp only [map_pure, Prod.map, id]
    · rw [bottomOnce_relabelSigner, bind_map_left]
      simp only [map_bind]
      refine bind_congr fun r => ?_
      rcases r with ⟨_ | tree, st'⟩
      · simp only [Prod.map, id, map_pure]
      · simp only [Prod.map, id, map_bind, map_pure, hpart, hsearch]
        rfl

/-- The operators of the top sessions of Game 4 on the state with the dealer after `σ` are the
operators of Game 4 with the hash calls after `σ`. -/
theorem rowsAnswer_relabelSigner (hzero : σ zeroSeed = zeroSeed) (pads : CellPadIndex C → Digest)
    (top : GenTree) (st : Tsig.SignerState C) (request : TopRequest C) :
    topFlagAnswerWith hash D (idealTopPart hash D pads (signatureTarget hash top))
        (dealerSearch hash) top (relabelSigner σ st) request =
      Prod.map id (relabelSigner σ) <$> topFlagAnswerWith (relabelTsig σ hash) D
        (idealTopPart (relabelTsig σ hash) D pads (signatureTarget (relabelTsig σ hash) top))
        (dealerSearch (relabelTsig σ hash)) top st request :=
  topFlagAnswerWith_relabelSigner σ hash D _ _ _ _
    (idealTopPart_relabelSigner σ hash D hzero pads top) (dealerSearch_relabelSigner σ hash) top st
    request

/-- The top tree of the forger on the dealer after `σ` is the top tree of the forger with the hash
calls after `σ`. -/
theorem dealerForgerTop_relabelDealer (spare : Bool) (dealer : Tsig.Dealer C) :
    dealerForgerTop hash spare (relabelDealer σ dealer) =
      dealerForgerTop (relabelTsig σ hash) spare dealer := rfl

end FlagAnswer

section Coalition

variable {ι : Type} {hs : OracleSpec ι} (hash : Tsig.Hash C (OracleComp (unifSpec + hs)))
  (D : Coalition C)

/-- The step of `corruptCoalition` at operator `i`. -/
def corruptStep (i : C.Party) : GameM hs C (Option (Tsig.Keys C)) :=
  if i ∈ D.1 then Tsig.operatorOracle (Tsig.scheme C hash) (.corrupt i) else pure none

/-- Corruption collects the available keys in operator order. -/
theorem corruptCoalition_eq_mapM : corruptCoalition hash D =
    (fun keys i => keys.getD i.val none) <$> C.parties.mapM (corruptStep hash D) := by
  simp only [corruptCoalition, bind_pure_comp]
  rfl

/-- For a coalition member the corruption step logs the request and enforces the corruption
limit. -/
theorem run_corruptStep_of_mem {i : C.Party} (hi : i ∈ D.1) (s : Tsig.SignerState C) :
    ((corruptStep hash D i).run s).run =
      (fun result => (result, [⟨Tsig.Request.corrupt i, result.1⟩])) <$>
        (if C.t - 1 < (insert i s.corrupt).card then pure ((none : Option (Tsig.Keys C)), s)
          else pure (some (s.dealer.keys i), { s with corrupt := insert i s.corrupt })) := by
  simp only [corruptStep, hi, ↓reduceIte]
  rfl

/-- For an operator outside the coalition the step returns no keys and adds no log entry. -/
theorem run_corruptStep_of_not_mem {i : C.Party} (hi : i ∉ D.1) (s : Tsig.SignerState C) :
    ((corruptStep hash D i).run s).run = pure (((none : Option (Tsig.Keys C)), s), ∅) := by
  simp only [corruptStep, hi, ↓reduceIte]
  rfl

/-- The steps of the corruption on the state with the dealer after `σ` are the steps on the state,
when `σ` fixes the keys of each operator of the coalition. -/
private theorem run_mapM_corruptStep_relabelSigner (hzero : σ zeroSeed = zeroSeed) (dealer : Tsig.Dealer C)
    (hfix : ∀ i ∈ D.1, relabelKeys σ (dealer.keys i) = dealer.keys i) (l : List C.Party)
    (s : Tsig.SignerState C) (hs : s.dealer = dealer) :
    ((l.mapM (corruptStep hash D)).run (relabelSigner σ s)).run =
      (fun p => ((p.1.1, relabelSigner σ p.1.2), p.2)) <$>
        ((l.mapM (corruptStep hash D)).run s).run := by
  induction l generalizing s with
  | nil => simp
  | cons i l ih =>
    simp only [List.mapM_cons, StateT.run_bind, WriterT.run_bind']
    by_cases hi : i ∈ D.1
    · rw [run_corruptStep_of_mem hash D hi, run_corruptStep_of_mem hash D hi]
      by_cases ht : C.t - 1 < (insert i s.corrupt).card
      · have ht' : C.t - 1 < (insert i (relabelSigner σ s).corrupt).card := ht
        simp [ht, ht', ih s hs]
      · have ht' : ¬ C.t - 1 < (insert i (relabelSigner σ s).corrupt).card := ht
        have hk : (relabelSigner σ s).dealer.keys i = s.dealer.keys i := by
          rw [show (relabelSigner σ s).dealer = relabelDealer σ s.dealer from rfl,
            keys_relabelDealer σ hzero, hs, hfix i hi]
        have hrel : ({ relabelSigner σ s with corrupt := insert i (relabelSigner σ s).corrupt } :
            Tsig.SignerState C) = relabelSigner σ { s with corrupt := insert i s.corrupt } := rfl
        simp only [ht, ht', ↓reduceIte, map_pure, pure_bind, hk, hrel]
        rw [ih { s with corrupt := insert i s.corrupt } hs]
        simp
    · rw [run_corruptStep_of_not_mem hash D hi, run_corruptStep_of_not_mem hash D hi]
      simp [ih s hs]

/-- The corruption of the coalition on the state with the dealer after `σ` is the corruption on
the state, when `σ` fixes the keys of each operator of the coalition. -/
theorem run_corruptCoalition_relabelSigner (hzero : σ zeroSeed = zeroSeed) (st : Tsig.SignerState C)
    (hfix : ∀ i ∈ D.1, relabelKeys σ (st.dealer.keys i) = st.dealer.keys i) :
    ((corruptCoalition hash D).run (relabelSigner σ st)).run =
      (fun p => ((p.1.1, relabelSigner σ p.1.2), p.2)) <$> ((corruptCoalition hash D).run st).run := by
  rw [corruptCoalition_eq_mapM]
  simp only [StateT.run_map, WriterT.run_map']
  rw [run_mapM_corruptStep_relabelSigner σ hash D hzero st.dealer hfix _ st rfl]
  simp only [Functor.map_map]
  rfl

end Coalition

section Place

attribute [local instance] Classical.propDecidable

variable {D : Coalition C} {u : {n : KeyName C // Hidden D n} → Seed} {w : SeedPriv C}
  (v : SeedPriv C)

/-- The dealer on the placeholders after the map of the placeholders is the dealer on the merged
keys. -/
theorem relabelDealer_placePriv (hu : TopPlaceholders D w u) (publicParam : PublicParam)
    (top : Tsig.TopTree) :
    relabelDealer (topPlaceMap D u v)
        ⟨publicParam, (mergePriv D w (placePriv D u)).term, (mergePriv D w (placePriv D u)).pair, top⟩ =
      ⟨publicParam, (mergePriv D w v).term, (mergePriv D w v).pair, top⟩ := by
  simp only [relabelDealer, topPlaceMap_mergePriv_term v hu, topPlaceMap_mergePriv_pair v hu]

/-- The map of the placeholders fixes the keys of each operator of the coalition on the
placeholders. -/
theorem relabelKeys_placePriv_of_mem (hu : TopPlaceholders D w u) (publicParam : PublicParam)
    (top : Tsig.TopTree) {i : C.Party} (hi : i ∈ D.1) :
    relabelKeys (topPlaceMap D u v) (Tsig.Dealer.keys
        ⟨publicParam, (mergePriv D w (placePriv D u)).term, (mergePriv D w (placePriv D u)).pair, top⟩ i) =
      Tsig.Dealer.keys
        ⟨publicParam, (mergePriv D w (placePriv D u)).term, (mergePriv D w (placePriv D u)).pair, top⟩ i := by
  have hfixed : ∀ {k : Seed}, (k = zeroSeed ∨ k ∈ openValues D w) → topPlaceMap D u v k = k :=
    fun hk => topPlaceMap_of_forall_ne D u v fun n e =>
      hk.elim (fun h0 => hu.2.2 n (e.trans h0)) (fun ho => hu.2.1 n (by rw [e]; exact ho))
  simp only [relabelKeys, Tsig.Dealer.keys]
  congr 1
  · funext T
    split_ifs with hT
    · have hnh : ¬ Hidden D (.term T) := fun hh => hh ⟨i, hi, hT⟩
      simp only [mergePriv, hnh, ↓reduceIte]
      exact hfixed (Or.inr ⟨.term T, (fun e => by cases e), hnh, rfl⟩)
    · exact hfixed (Or.inl rfl)
  · funext j
    split_ifs with hj
    · exact hfixed (Or.inl rfl)
    · have hnh : ¬ Hidden D (.pair (C.pairOf i j (Ne.symm hj))) := by
        unfold Hidden Committee.pairOf
        split_ifs <;> simp [hi]
      simp only [mergePriv, hnh, ↓reduceIte]
      exact hfixed (Or.inr ⟨.pair _, (fun e => by cases e), hnh, rfl⟩)

end Place

end ThresholdLeanXmss.Dkg.TreeGeneration
