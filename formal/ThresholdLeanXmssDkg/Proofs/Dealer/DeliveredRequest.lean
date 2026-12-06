module

public import ThresholdLeanXmssDkg.Proofs.Dealer.DeliveredMain
public import ThresholdLeanXmssDkg.Proofs.TopSigning.Simulation.Games

/-!
# Agreement of signing and top-session requests

The state map gives the forger the eager trees and combines its prefix log with subsequent
dealer entries other than tree requests.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E : Type}

/-- A logged tree request. -/
def IsTreeEntry : ((r : Tsig.Request C) × Tsig.OperatorSpec C r) → Bool
  | ⟨.tree _, _⟩ => true
  | _ => false

/-- **Forgery game state from the dealer state**. Use eager trees and append the dealer's log
entries after its prefix to the forger's prefix, omitting tree requests from those entries. -/
def dealtSideOf (eager : Fin (2 ^ LAYER_HEIGHT) → Option (Option Tsig.BottomTree))
    (prefixL prefixR : QueryLog (Tsig.OperatorSpec C)) (x : DealerSide C) :
    Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C) :=
  ({ x.1 with trees := eager }, prefixR ++ (x.2.drop prefixL.length).filter fun e => !IsTreeEntry e)

/-- A round 1 request does not read the trees. -/
private theorem answer_round1_trees {m : Type → Type} [Monad m] [LawfulMonad m] (hash : Tsig.Hash C m)
    (st : Tsig.SignerState C) (trees : Fin (2 ^ LAYER_HEIGHT) → Option (Option Tsig.BottomTree))
    (i : C.Party) (J : C.Quorum) (leafIndex : LeafIndex) (message : Message) :
    Tsig.answer hash { st with trees := trees } (.round1 i J leafIndex message) =
      (fun x => (x.1, { x.2 with trees := trees })) <$>
        Tsig.answer hash st (.round1 i J leafIndex message) := by
  simp only [Tsig.answer]
  split_ifs <;> simp

/-- The log map after one more entry that is not a tree request. -/
private theorem dealtSideOf_append (eager : Fin (2 ^ LAYER_HEIGHT) → Option (Option Tsig.BottomTree))
    (prefixL prefixR : QueryLog (Tsig.OperatorSpec C)) (st : Tsig.SignerState C)
    (log : QueryLog (Tsig.OperatorSpec C)) (e : (r : Tsig.Request C) × Tsig.OperatorSpec C r)
    (he : IsTreeEntry e = false) (hlog : prefixL.length ≤ log.length) :
    (dealtSideOf eager prefixL prefixR (st, log ++ [e])).2 =
      (dealtSideOf eager prefixL prefixR (st, log)).2 ++ [e] := by
  simp [dealtSideOf, List.drop_append_of_le_length hlog, List.filter_append, he]

/-- The log map after one more tree request. -/
private theorem dealtSideOf_append_tree (eager : Fin (2 ^ LAYER_HEIGHT) → Option (Option Tsig.BottomTree))
    (prefixL prefixR : QueryLog (Tsig.OperatorSpec C)) (st : Tsig.SignerState C)
    (log : QueryLog (Tsig.OperatorSpec C)) (e : (r : Tsig.Request C) × Tsig.OperatorSpec C r)
    (he : IsTreeEntry e = true) (hlog : prefixL.length ≤ log.length) :
    (dealtSideOf eager prefixL prefixR (st, log ++ [e])).2 =
      (dealtSideOf eager prefixL prefixR (st, log)).2 := by
  simp [dealtSideOf, List.drop_append_of_le_length hlog, List.filter_append, he]

/-- A tree request releases no operator. -/
theorem signersAt_filter_not_tree (leafIndex : LeafIndex) (message : Message)
    (log : QueryLog (Tsig.OperatorSpec C)) :
    Tsig.signersAt (log.filter fun e => !IsTreeEntry e) leafIndex message =
      Tsig.signersAt log leafIndex message := by
  have hlist : ∀ l : QueryLog (Tsig.OperatorSpec C),
      (l.filter fun e => !IsTreeEntry e).filterMap
          (fun entry => Tsig.signerOf leafIndex message entry.1 entry.2) =
        l.filterMap fun entry => Tsig.signerOf leafIndex message entry.1 entry.2 := by
    intro l
    induction l with
    | nil => rfl
    | cons e l ih =>
      obtain ⟨r, a⟩ := e
      cases r with
      | tree b =>
        rw [List.filter_cons_of_neg (by simp [IsTreeEntry]), ih,
          List.filterMap_cons_none (by simp [Tsig.signerOf])]
      | corrupt i =>
        rw [List.filter_cons_of_pos (by simp [IsTreeEntry]), List.filterMap_cons,
          List.filterMap_cons, ih]
      | round1 i J leafIndex' message' =>
        rw [List.filter_cons_of_pos (by simp [IsTreeEntry]), List.filterMap_cons,
          List.filterMap_cons, ih]
      | round2 i J leafIndex' message' parts =>
        rw [List.filter_cons_of_pos (by simp [IsTreeEntry]), List.filterMap_cons,
          List.filterMap_cons, ih]
  simp only [Tsig.signersAt, hlist]

/-- **The log map keeps the released operators**, when the two prefixes release the same
operators. -/
private theorem signersAt_dealtSideOf (eager : Fin (2 ^ LAYER_HEIGHT) → Option (Option Tsig.BottomTree))
    (prefixL prefixR rest : QueryLog (Tsig.OperatorSpec C)) (st : Tsig.SignerState C)
    (leafIndex : LeafIndex) (message : Message)
    (hprefix : Tsig.signersAt prefixR leafIndex message = Tsig.signersAt prefixL leafIndex message) :
    Tsig.signersAt (dealtSideOf eager prefixL prefixR (st, prefixL ++ rest)).2 leafIndex message =
      Tsig.signersAt (prefixL ++ rest) leafIndex message := by
  have happend : ∀ a b : QueryLog (Tsig.OperatorSpec C),
      Tsig.signersAt (a ++ b) leafIndex message =
        Tsig.signersAt a leafIndex message ∪ Tsig.signersAt b leafIndex message := by
    intro a b
    simp [Tsig.signersAt, List.filterMap_append, List.toFinset_append]
  simp only [dealtSideOf, List.drop_left, happend, signersAt_filter_not_tree, hprefix]

/-- The check of a forgery reads the log only through the released operators. -/
private theorem checkForgery_congr_log {ι SecretKey : Type} {hs : OracleSpec ι}
    (scheme : Tsig.Scheme hs C SecretKey) (out : Tsig.PublicOutput) (sk : SecretKey)
    (forgery : Tsig.Forgery) (log log' : QueryLog (Tsig.OperatorSpec C))
    (h : Tsig.signersAt log forgery.signature.leafIndex forgery.message =
      Tsig.signersAt log' forgery.signature.leafIndex forgery.message) :
    Tsig.checkForgery scheme out sk (forgery, log) = Tsig.checkForgery scheme out sk (forgery, log') := by
  simp only [Tsig.checkForgery, h]

/-- **The test of the dealer is the check of the forger on the mapped log**, on the settled trees
of the dealer, when the two log prefixes release the same operators. -/
theorem dealerTest_lawEq_checkForgery_dealtSide (aes : Aes) (D : Coalition C) (top : GenTree)
    (stD : Tsig.SignerState C) (eager : Fin (2 ^ LAYER_HEIGHT) → Option (Option Tsig.BottomTree))
    (prefixL prefixR rest : QueryLog (Tsig.OperatorSpec C)) (st : Tsig.SignerState C)
    (forgery : Tsig.Forgery) (out : Tsig.PublicOutput) (sk : Tsig.SignerState C)
    (hsk : sk.dealer = stD.dealer) (hout : out.publicKey = ⟨top.root, stD.dealer.publicParam⟩)
    (hprefix : ∀ leafIndex message, Tsig.signersAt prefixR leafIndex message =
      Tsig.signersAt prefixL leafIndex message) :
    LawEq (DealerTreesSettled (hiddenHash (romHash C aes) D).toHash stD)
      (dealerTest aes D top stD (prefixL ++ rest) forgery)
      (Tsig.checkForgery (Tsig.scheme C (hiddenHash (romHash C aes) D).toHash) out sk
        (forgery, (dealtSideOf eager prefixL prefixR (st, prefixL ++ rest)).2)) := by
  rw [checkForgery_congr_log _ out sk forgery _ (prefixL ++ rest)
    (signersAt_dealtSideOf eager prefixL prefixR rest st _ _ (hprefix _ _))]
  exact dealerTest_lawEq_checkForgery top stD (prefixL ++ rest) forgery out sk hsk hout

section Round1

variable (aes : Aes) (D : Coalition C) [Field E] [Algebra Bit E] (K : Constants C E)
  (circuits : RowCircuits) (settings : Settings) (ceremonies : ℕ)

/-- A request of the signing on the dealer main is the request of `dealerRequests`. -/
theorem dealerMainImpl_request_run (A : DkgForger HashSpec C E) (top : GenTree)
    (init : DealerSide C) (dealt seeds : C.Term → Seed) (keys : C.Party → Option (Tsig.Keys C))
    (r : Tsig.Request C) (s : CeremonyState C A.net.State (DealerSide C)) :
    (dealerMainImpl aes D K circuits settings ceremonies A top init dealt seeds keys
        (.inr (.inl (.inr (.inl r))))).run s =
      (fun y => (y.1, { s with aux := y.2 })) <$>
        (dealerRequests aes D s.held.public top (.inl r)).run s.aux := by
  change (auxRequest publicRoles (dealerHybridAux aes D top init) (.request r)).run s = _
  simp only [auxRequest, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift]
  simp only [StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, map_eq_bind_pure_comp,
    Function.comp_def]
  rfl

/-- A top request on the dealer main is the top request of `dealerRequests`. -/
theorem dealerMainImpl_topRequest_run (A : DkgForger HashSpec C E) (top : GenTree)
    (init : DealerSide C) (dealt seeds : C.Term → Seed) (keys : C.Party → Option (Tsig.Keys C))
    (r : TopRequest C) (s : CeremonyState C A.net.State (DealerSide C)) :
    (dealerMainImpl aes D K circuits settings ceremonies A top init dealt seeds keys
        (.inr (.inl (.inr (.inr r))))).run s =
      (fun y => (y.1, { s with aux := y.2 })) <$>
        (dealerRequests aes D s.held.public top (.inr r)).run s.aux := by
  change (auxRequest publicRoles (dealerHybridAux aes D top init) (.top r)).run s = _
  simp only [auxRequest, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift]
  simp only [StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, map_eq_bind_pure_comp,
    Function.comp_def]
  rfl

/-- A round 1 request on the dealer main, unfolded. -/
private theorem dealerMainImpl_round1_run (A : DkgForger HashSpec C E) (top : GenTree) (init : DealerSide C)
    (dealt seeds : C.Term → Seed) (keys : C.Party → Option (Tsig.Keys C)) (i : C.Party)
    (J : C.Quorum) (leafIndex : LeafIndex) (message : Message)
    (s : CeremonyState C A.net.State (DealerSide C)) :
    (dealerMainImpl aes D K circuits settings ceremonies A top init dealt seeds keys
        (.inr (.inl (.inr (.inl (.round1 i J leafIndex message)))))).run s =
      (fun y => (y.1, { s with aux := y.2 })) <$>
        (if requestGuard D s.held.public (.round1 i J leafIndex message) then
          (fun x => (x.1, (x.2, s.aux.2 ++ [⟨Tsig.Request.round1 i J leafIndex message, x.1⟩]))) <$>
            Tsig.answer (hiddenHash (romHash C aes) D).toHash s.aux.1 (.round1 i J leafIndex message)
        else pure (none, s.aux)) := by
  change (auxRequest publicRoles (dealerHybridAux aes D top init)
    (.request (.round1 i J leafIndex message))).run s = _
  have answer : (dealerRequests aes D s.held.public top (.inl (.round1 i J leafIndex message))).run
      s.aux =
      (if requestGuard D s.held.public (.round1 i J leafIndex message) then
          (fun x => (x.1, (x.2, s.aux.2 ++ [⟨Tsig.Request.round1 i J leafIndex message, x.1⟩]))) <$>
            Tsig.answer (hiddenHash (romHash C aes) D).toHash s.aux.1 (.round1 i J leafIndex message)
        else pure (none, s.aux)) := rfl
  simp only [auxRequest, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift]
  erw [answer]
  simp only [StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, map_eq_bind_pure_comp,
    Function.comp_def]
  rfl

/-- A round 1 request on the flat forger, unfolded. -/
private theorem flatForgerImpl_round1_run (A : DkgForger HashSpec C E) (top : GenTree) (data : Dealt C)
    (seeds : C.Term → Seed) (keys : C.Party → Option (Tsig.Keys C)) (i : C.Party)
    (J : C.Quorum) (leafIndex : LeafIndex) (message : Message)
    (s : CeremonyState C A.net.State Unit) (p : Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C)) :
    (flatForgerImpl aes D K circuits settings ceremonies top data seeds keys A
        (.inr (.inl (.inr (.inl (.round1 i J leafIndex message)))))).run (s, p) =
      (fun y => (y.1, (s, y.2))) <$>
        (if (s.held.public.publicParam i).isSome = true then
          (fun x => (x.1, (x.2, p.2 ++ [⟨Tsig.Request.round1 i J leafIndex message, x.1⟩]))) <$>
            liftStreams (C := C) (Tsig.answer (Tsig.romHash C) p.1 (.round1 i J leafIndex message))
        else pure (none, p)) := by
  simp only [flatForgerImpl, pairStateImpl, StateT.run_mk, univForgerImpl, StateT.run_bind,
    StateT.run_get, pure_bind, StateT.run_lift, signUniv]
  by_cases h : (s.held.public.publicParam i).isSome = true
  · simp only [h, ↓reduceIte, simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind,
      StateT.run_pure, dealtSide, streamSideImpl, StateT.run_mk, writerStateImpl, dealtOperators,
      QueryImpl.add_apply_inl, staticOperators, Tsig.operatorOracle, Tsig.scheme, WriterT.run_mk,
      liftStreams_map, map_bind, bind_map_left, Functor.map_map, map_pure]
    rw [map_eq_bind_pure_comp]
    rfl
  · simp only [h, Bool.false_eq_true, ↓reduceIte, map_pure]
    rfl

/-- The lift of an answer of the forger is the answer on the hidden hash of the dealer. -/
theorem liftStreams_answer (st : Tsig.SignerState C) (r : Tsig.Request C) :
    liftStreams (C := C) (Tsig.answer (Tsig.romHash C) st r) =
      Tsig.answer (hiddenHash (romHash C aes) D).toHash st r :=
  ThresholdLeanXmss.Reduction.MapMonad.answer_map_monad
    (fun {β} (x : OracleComp (unifSpec + HashSpec) β) => Dkg.liftStreams (C := C) x)
    (fun b => by simp [Dkg.liftStreams]) (fun x f => by simp [Dkg.liftStreams]) _ st r

/-- The lift of a round 1 answer of the forger is the answer of the dealer with the eager trees. -/
private theorem liftStreams_answer_round1 (st : Tsig.SignerState C)
    (eager : Fin (2 ^ LAYER_HEIGHT) → Option (Option Tsig.BottomTree)) (i : C.Party) (J : C.Quorum)
    (leafIndex : LeafIndex) (message : Message) :
    liftStreams (C := C) (Tsig.answer (Tsig.romHash C) { st with trees := eager }
        (.round1 i J leafIndex message)) =
      (fun x => (x.1, { x.2 with trees := eager })) <$>
        Tsig.answer (hiddenHash (romHash C aes) D).toHash st (.round1 i J leafIndex message) := by
  rw [liftStreams_answer]
  exact answer_round1_trees _ st eager i J leafIndex message

/-- **A round 1 request has one answer on the two handlers** when the forger state has the public
part of the dealer state and the log of the dealer is longer than its prefix. -/
private theorem dealerMainImpl_flat_round1 (A : DkgForger HashSpec C E) (top : GenTree)
    (init : DealerSide C) (dealt seeds : C.Term → Seed) (keys : C.Party → Option (Tsig.Keys C))
    (data : Dealt C) (eager : Fin (2 ^ LAYER_HEIGHT) → Option (Option Tsig.BottomTree))
    (prefixL prefixR : QueryLog (Tsig.OperatorSpec C)) (i : C.Party) (J : C.Quorum)
    (leafIndex : LeafIndex) (message : Message) (s : CeremonyState C A.net.State (DealerSide C))
    (hpub : (forgerStateOf keys s).held.public = s.held.public)
    (hlog : prefixL.length ≤ s.aux.2.length) :
    (fun p => (p.1, flatStateOf keys (dealtSideOf eager prefixL prefixR) p.2)) <$>
        (dealerMainImpl aes D K circuits settings ceremonies A top init dealt seeds keys
          (.inr (.inl (.inr (.inl (.round1 i J leafIndex message)))))).run s =
      (flatForgerImpl aes D K circuits settings ceremonies top data seeds keys A
        (.inr (.inl (.inr (.inl (.round1 i J leafIndex message)))))).run
        (flatStateOf keys (dealtSideOf eager prefixL prefixR) s) := by
  rw [dealerMainImpl_round1_run, flatStateOf, flatForgerImpl_round1_run, hpub]
  by_cases h : (s.held.public.publicParam i).isSome = true
  · have hguard : requestGuard D s.held.public (.round1 i J leafIndex message) := h
    simp only [hguard, h, ↓reduceIte, Functor.map_map]
    rw [show (dealtSideOf eager prefixL prefixR s.aux).1 = { s.aux.1 with trees := eager } from rfl,
      liftStreams_answer_round1, Functor.map_map]
    erw [Functor.map_map]
    refine congrArg (fun f => f <$> Tsig.answer (hiddenHash (romHash C aes) D).toHash s.aux.1
      (.round1 i J leafIndex message)) (funext fun (x : Tsig.OperatorSpec C
        (.round1 i J leafIndex message) × Tsig.SignerState C) => ?_)
    simp only [flatStateOf, forgerStateOf]
    exact congrArg (fun log => (x.1, forgerStateOf keys s, ({ x.2 with trees := eager }, log)))
      (dealtSideOf_append eager prefixL prefixR x.2 s.aux.2
        ⟨Tsig.Request.round1 i J leafIndex message, x.1⟩ rfl hlog)
  · have hguard : ¬ requestGuard D s.held.public (.round1 i J leafIndex message) := h
    simp only [hguard, h, ↓reduceIte, map_pure, Bool.false_eq_true]
    rfl

end Round1

section Round2

/-- A round 2 answer on the eager trees has the law of the answer on the cached trees, when the
cache misses or holds the eager tree, and a miss builds the eager tree in each good world. -/
private theorem answer_round2_lawEq_eager {good : World HashSpec C → Prop}
    (hash : Tsig.Hash C (OracleComp (unifSpec + StreamWorld HashSpec C))) (st : Tsig.SignerState C)
    (eager : Fin (2 ^ LAYER_HEIGHT) → Option (Option Tsig.BottomTree)) (i : C.Party) (J : C.Quorum)
    (leafIndex : LeafIndex) (message : Message) (parts : C.Party → Digest)
    (tree : Option Tsig.BottomTree) (heager : eager (Tsig.treeOf leafIndex) = some tree)
    (hcache : st.trees (Tsig.treeOf leafIndex) = none ∨ st.trees (Tsig.treeOf leafIndex) = some tree)
    (settled : st.trees (Tsig.treeOf leafIndex) = none → ∀ w, good w →
      Settled w (Tsig.bottomTree hash st.dealer.publicParam st.dealer.seeds st.dealer.top
        (Tsig.treeOf leafIndex)) tree) :
    LawEq good ((fun x => (x.1, { x.2 with trees := eager })) <$>
        Tsig.answer hash st (.round2 i J leafIndex message parts))
      (Tsig.answer hash { st with trees := eager } (.round2 i J leafIndex message parts)) := by
  simp only [Tsig.answer]
  split_ifs with hrefuse
  · exact LawEq.of_eq (map_pure _ _)
  · have hR : Tsig.bottomOnce hash { st with trees := eager } (Tsig.treeOf leafIndex) =
        pure (tree, { st with trees := eager }) := by
      simp only [Tsig.bottomOnce, heager]
    rw [hR, pure_bind]
    rcases hcache with hmiss | hhit
    · have hL : Tsig.bottomOnce hash st (Tsig.treeOf leafIndex) =
          Tsig.bottomTree hash st.dealer.publicParam st.dealer.seeds st.dealer.top
            (Tsig.treeOf leafIndex) >>= fun tree => pure (tree,
              { st with trees := Function.update st.trees (Tsig.treeOf leafIndex) (some tree) }) := by
        simp only [Tsig.bottomOnce, hmiss]
      rw [hL, bind_assoc, map_bind]
      simp only [pure_bind]
      refine (LawEq.bind_settled (settled hmiss) _).trans (LawEq.of_eq ?_)
      cases tree <;> simp
    · have hL : Tsig.bottomOnce hash st (Tsig.treeOf leafIndex) = pure (tree, st) := by
        simp only [Tsig.bottomOnce, hhit]
      rw [hL, pure_bind]
      refine LawEq.of_eq ?_
      cases tree <;> simp

/-- A tree answer on the cached trees has the law of the dealt answer, when the cache misses or
holds the eager tree, a miss builds the eager tree in each good world, and the opened randomizer
is settled in each good world. -/
private theorem answer_tree_lawEq_eager {good : World HashSpec C → Prop}
    (hash : Tsig.Hash C (OracleComp (unifSpec + StreamWorld HashSpec C))) (st : Tsig.SignerState C)
    (eager : Fin (2 ^ LAYER_HEIGHT) → Option (Option Tsig.BottomTree)) (b : Fin (2 ^ LAYER_HEIGHT))
    (tree : Option Tsig.BottomTree) (opened : Digest) (heager : eager b = some tree)
    (hcache : st.trees b = none ∨ st.trees b = some tree)
    (settled : st.trees b = none → ∀ w, good w →
      Settled w (Tsig.bottomTree hash st.dealer.publicParam st.dealer.seeds st.dealer.top b) tree)
    (settledOpen : ∀ w, good w →
      Settled w (Tsig.F hash st.dealer.seeds (.randomizer .top (UInt32.ofNat b.val))) opened) :
    LawEq good ((fun x => (x.1, { x.2 with trees := eager })) <$> Tsig.answer hash st (.tree b))
      (pure (tree.map (·, opened), { st with trees := eager })) := by
  simp only [Tsig.answer]
  rcases hcache with hmiss | hhit
  · have hL : Tsig.bottomOnce hash st b =
        Tsig.bottomTree hash st.dealer.publicParam st.dealer.seeds st.dealer.top b >>= fun tree =>
          pure (tree, { st with trees := Function.update st.trees b (some tree) }) := by
      simp only [Tsig.bottomOnce, hmiss]
    rw [hL, bind_assoc, map_bind]
    simp only [pure_bind]
    refine (LawEq.bind_settled (settled hmiss) _).trans ?_
    cases tree with
    | none => exact LawEq.of_eq (by simp)
    | some t =>
      simp only [map_bind]
      exact (LawEq.bind_settled settledOpen _).trans (LawEq.of_eq (by simp))
  · have hL : Tsig.bottomOnce hash st b = pure (tree, st) := by
      simp only [Tsig.bottomOnce, hhit]
    rw [hL, pure_bind]
    cases tree with
    | none => exact LawEq.of_eq (by simp)
    | some t =>
      simp only [map_bind]
      exact (LawEq.bind_settled settledOpen _).trans (LawEq.of_eq (by simp))

/-- The lift of a top answer of the forger is the top answer on the hidden hash of the dealer. -/
private theorem liftStreams_topAnswer (aes : Aes) (D : Coalition C) (top : GenTree) (st : Tsig.SignerState C)
    (r : TopRequest C) :
    liftStreams (C := C) (topAnswer (Tsig.romHash C) D top st r) =
      topAnswer (hiddenHash (romHash C aes) D).toHash D top st r := by
  simp only [Dkg.liftStreams, topAnswer, topAnswerWith_map, realTopPart_map, realTopSearch_map]
  rfl

/-- A top answer on the eager trees has the law of the top answer on the cached trees, when the
cache misses or holds the eager tree, and a miss builds the eager tree in each good world. -/
private theorem topAnswer_lawEq_eager {good : World HashSpec C → Prop}
    (hash : Tsig.Hash C (OracleComp (unifSpec + StreamWorld HashSpec C))) (D : Coalition C)
    (top : GenTree) (st : Tsig.SignerState C)
    (eager : Fin (2 ^ LAYER_HEIGHT) → Option (Option Tsig.BottomTree)) (r : TopRequest C)
    (tree : Option Tsig.BottomTree) (heager : eager (topRequestTree r) = some tree)
    (hcache : st.trees (topRequestTree r) = none ∨ st.trees (topRequestTree r) = some tree)
    (settled : st.trees (topRequestTree r) = none → ∀ w, good w →
      Settled w (Tsig.bottomTree hash st.dealer.publicParam st.dealer.seeds st.dealer.top
        (topRequestTree r)) tree) :
    LawEq good ((fun x => (x.1, { x.2 with trees := eager })) <$> topAnswer hash D top st r)
      (topAnswer hash D top { st with trees := eager } r) := by
  rw [topAnswer_eq_topAnswerAfter, topAnswer_eq_topAnswerAfter]
  have hR : Tsig.bottomOnce hash { st with trees := eager } (topRequestTree r) =
      pure (tree, { st with trees := eager }) := by
    simp only [Tsig.bottomOnce, heager]
  rw [hR]
  rcases hcache with hmiss | hhit
  · have hL : Tsig.bottomOnce hash st (topRequestTree r) =
        Tsig.bottomTree hash st.dealer.publicParam st.dealer.seeds st.dealer.top
          (topRequestTree r) >>= fun tree => pure (tree,
            { st with trees := Function.update st.trees (topRequestTree r) (some tree) }) := by
      simp only [Tsig.bottomOnce, hmiss]
    rw [hL]
    cases r with
    | round1 i J b =>
      simp only [topAnswerAfter]
      split_ifs
      · exact LawEq.of_eq (map_pure _ _)
      · rw [bind_assoc, map_bind]
        simp only [pure_bind]
        refine (LawEq.bind_settled (settled hmiss) _).trans (LawEq.of_eq ?_)
        cases tree <;> simp [realTopPart]
    | round2 i J b parts =>
      simp only [topAnswerAfter]
      split_ifs
      · exact LawEq.of_eq (map_pure _ _)
      · rw [bind_assoc, map_bind]
        simp only [pure_bind]
        refine (LawEq.bind_settled (settled hmiss) _).trans (LawEq.of_eq ?_)
        cases tree
        · simp
        · simp only [map_pure, map_bind]
          rfl
  · have hL : Tsig.bottomOnce hash st (topRequestTree r) = pure (tree, st) := by
      simp only [Tsig.bottomOnce, hhit]
    rw [hL]
    cases r with
    | round1 i J b =>
      simp only [topAnswerAfter]
      split_ifs
      · exact LawEq.of_eq (map_pure _ _)
      · simp only [pure_bind]
        refine LawEq.of_eq ?_
        cases tree <;> simp [realTopPart]
    | round2 i J b parts =>
      simp only [topAnswerAfter]
      split_ifs
      · exact LawEq.of_eq (map_pure _ _)
      · simp only [pure_bind]
        refine LawEq.of_eq ?_
        cases tree
        · simp
        · simp only [map_pure, map_bind]
          rfl

end Round2

section Flat2

variable (aes : Aes) (D : Coalition C) [Field E] [Algebra Bit E] (K : Constants C E)
  (circuits : RowCircuits) (settings : Settings) (ceremonies : ℕ)

/-- **A round 2 request has one law on the two handlers** when the forger state has the public part
of the dealer state, the log of the dealer is longer than its prefix, and the cache of the dealer
misses or holds the eager tree, which a miss builds in each good world. -/
private theorem dealerMainImpl_flat_round2 (A : DkgForger HashSpec C E) (top : GenTree)
    (init : DealerSide C) (dealt seeds : C.Term → Seed) (keys : C.Party → Option (Tsig.Keys C))
    (data : Dealt C) (eager : Fin (2 ^ LAYER_HEIGHT) → Option (Option Tsig.BottomTree))
    (prefixL prefixR : QueryLog (Tsig.OperatorSpec C)) (i : C.Party) (J : C.Quorum)
    (leafIndex : LeafIndex) (message : Message) (parts : C.Party → Digest)
    (s : CeremonyState C A.net.State (DealerSide C)) {good : World HashSpec C → Prop}
    (hpub : (forgerStateOf keys s).held.public = s.held.public)
    (hlog : prefixL.length ≤ s.aux.2.length)
    (tree : Option Tsig.BottomTree) (heager : eager (Tsig.treeOf leafIndex) = some tree)
    (hcache : s.aux.1.trees (Tsig.treeOf leafIndex) = none ∨
      s.aux.1.trees (Tsig.treeOf leafIndex) = some tree)
    (settled : s.aux.1.trees (Tsig.treeOf leafIndex) = none → ∀ w, good w →
      Settled w (Tsig.bottomTree (hiddenHash (romHash C aes) D).toHash s.aux.1.dealer.publicParam
        s.aux.1.dealer.seeds s.aux.1.dealer.top (Tsig.treeOf leafIndex)) tree) :
    LawEq good ((fun p => (p.1, flatStateOf keys (dealtSideOf eager prefixL prefixR) p.2)) <$>
        (dealerMainImpl aes D K circuits settings ceremonies A top init dealt seeds keys
          (.inr (.inl (.inr (.inl (.round2 i J leafIndex message parts)))))).run s)
      ((flatForgerImpl aes D K circuits settings ceremonies top data seeds keys A
        (.inr (.inl (.inr (.inl (.round2 i J leafIndex message parts)))))).run
        (flatStateOf keys (dealtSideOf eager prefixL prefixR) s)) := by
  rw [dealerMainImpl_request_run, flatStateOf]
  simp only [flatForgerImpl, pairStateImpl, StateT.run_mk, univForgerImpl, StateT.run_bind,
    StateT.run_get, pure_bind, StateT.run_lift, signUniv, hpub, dealerRequests, requestGuard]
  by_cases h : (s.held.public.publicParam i).isSome = true ∧
    (heldParam D s.held.public).isSome = true ∧ (heldTree D s.held.public .top).isSome = true ∧
    (heldTree D s.held.public (.bottom (Tsig.treeOf leafIndex))).isSome = true
  · simp only [h, and_self, ↓reduceIte, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
      StateT.run_bind, StateT.run_pure, dealtSide, streamSideImpl, StateT.run_mk, writerStateImpl,
      dealtOperators, QueryImpl.add_apply_inl, staticOperators, Tsig.operatorOracle, Tsig.scheme,
      WriterT.run_mk, liftStreams_map, map_bind, bind_map_left, Functor.map_map, map_pure]
    rw [show (dealtSideOf eager prefixL prefixR s.aux).1 = { s.aux.1 with trees := eager } from rfl,
      liftStreams_answer aes D]
    let g : Tsig.OperatorSpec C (.round2 i J leafIndex message parts) × Tsig.SignerState C →
        Tsig.OperatorSpec C (.round2 i J leafIndex message parts) ×
          (CeremonyState C A.net.State Unit × (Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C))) :=
      fun a => (a.1, forgerStateOf keys s, a.2,
        (dealtSideOf eager prefixL prefixR s.aux).2 ++ [⟨.round2 i J leafIndex message parts, a.1⟩])
    refine (LawEq.of_eq ?_).trans ((LawEq.map_left (answer_round2_lawEq_eager
      (hiddenHash (romHash C aes) D).toHash s.aux.1 eager i J leafIndex message parts tree heager
      hcache settled) g).trans (LawEq.of_eq ?_))
    · rw [Functor.map_map]
      refine congrArg (fun f => f <$> Tsig.answer (hiddenHash (romHash C aes) D).toHash s.aux.1
        (.round2 i J leafIndex message parts)) (funext fun (x : Tsig.OperatorSpec C
          (.round2 i J leafIndex message parts) × Tsig.SignerState C) => ?_)
      exact congrArg (fun log => (x.1, forgerStateOf keys s, ({ x.2 with trees := eager }, log)))
        (dealtSideOf_append eager prefixL prefixR x.2 s.aux.2
          ⟨Tsig.Request.round2 i J leafIndex message parts, x.1⟩ rfl hlog)
    · rw [map_eq_bind_pure_comp]
      rfl
  · simp only [h, ↓reduceIte, map_pure]
    exact LawEq.of_eq rfl

/-- **A tree request has one law on the two handlers** when the forger state has the public part of
the dealer state, the log of the dealer is longer than its prefix, the cache of the dealer misses or
holds the eager tree, which a miss builds in each good world, and the dealt answer is the eager tree
with the settled opened randomizer. -/
private theorem dealerMainImpl_flat_tree (A : DkgForger HashSpec C E) (top : GenTree)
    (init : DealerSide C) (dealt seeds : C.Term → Seed) (keys : C.Party → Option (Tsig.Keys C))
    (data : Dealt C) (eager : Fin (2 ^ LAYER_HEIGHT) → Option (Option Tsig.BottomTree))
    (prefixL prefixR : QueryLog (Tsig.OperatorSpec C)) (b : Fin (2 ^ LAYER_HEIGHT))
    (s : CeremonyState C A.net.State (DealerSide C)) {good : World HashSpec C → Prop}
    (hpub : (forgerStateOf keys s).held.public = s.held.public)
    (hlog : prefixL.length ≤ s.aux.2.length)
    (tree : Option Tsig.BottomTree) (opened : Digest) (heager : eager b = some tree)
    (hcache : s.aux.1.trees b = none ∨ s.aux.1.trees b = some tree)
    (settled : s.aux.1.trees b = none → ∀ w, good w →
      Settled w (Tsig.bottomTree (hiddenHash (romHash C aes) D).toHash s.aux.1.dealer.publicParam
        s.aux.1.dealer.seeds s.aux.1.dealer.top b) tree)
    (settledOpen : ∀ w, good w → Settled w (Tsig.F (hiddenHash (romHash C aes) D).toHash
      s.aux.1.dealer.seeds (.randomizer .top (UInt32.ofNat b.val))) opened)
    (hbottom : data.bottom b = tree.map (·, opened)) :
    LawEq good ((fun p => (p.1, flatStateOf keys (dealtSideOf eager prefixL prefixR) p.2)) <$>
        (dealerMainImpl aes D K circuits settings ceremonies A top init dealt seeds keys
          (.inr (.inl (.inr (.inl (.tree b)))))).run s)
      ((flatForgerImpl aes D K circuits settings ceremonies top data seeds keys A
        (.inr (.inl (.inr (.inl (.tree b)))))).run
        (flatStateOf keys (dealtSideOf eager prefixL prefixR) s)) := by
  rw [dealerMainImpl_request_run, flatStateOf]
  simp only [flatForgerImpl, pairStateImpl, StateT.run_mk, univForgerImpl, StateT.run_bind,
    StateT.run_get, pure_bind, StateT.run_lift, signUniv, hpub, dealerRequests, requestGuard]
  by_cases h : (heldParam D s.held.public).isSome = true ∧
    (heldTree D s.held.public .top).isSome = true ∧
    (heldTree D s.held.public (.bottom b)).isSome = true
  · simp only [h, and_self, ↓reduceIte, Functor.map_map]
    let g : Tsig.OperatorSpec C (.tree b) × Tsig.SignerState C →
        Tsig.OperatorSpec C (.tree b) ×
          (CeremonyState C A.net.State Unit × (Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C))) :=
      fun a => (a.1, forgerStateOf keys s, a.2, (dealtSideOf eager prefixL prefixR s.aux).2)
    refine (LawEq.of_eq ?_).trans ((LawEq.map_left (answer_tree_lawEq_eager
      (hiddenHash (romHash C aes) D).toHash s.aux.1 eager b tree opened heager hcache settled
      settledOpen) g).trans (LawEq.of_eq ?_))
    · erw [Functor.map_map]
      refine congrArg (fun f => f <$> Tsig.answer (hiddenHash (romHash C aes) D).toHash s.aux.1
        (.tree b)) (funext fun (x : Tsig.OperatorSpec C (.tree b) × Tsig.SignerState C) => ?_)
      exact congrArg (fun log => (x.1, forgerStateOf keys s, ({ x.2 with trees := eager }, log)))
        (dealtSideOf_append_tree eager prefixL prefixR x.2 s.aux.2 ⟨.tree b, x.1⟩ rfl hlog)
    · erw [map_pure]
      simp only [hbottom]
      rfl
  · simp only [h, ↓reduceIte, map_pure]
    exact LawEq.of_eq rfl

/-- Both handlers refuse a further corruption. -/
private theorem dealerMainImpl_flat_corrupt (A : DkgForger HashSpec C E) (top : GenTree)
    (init : DealerSide C) (dealt seeds : C.Term → Seed) (keys : C.Party → Option (Tsig.Keys C))
    (data : Dealt C) (G : DealerSide C → Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C))
    (i : C.Party) (s : CeremonyState C A.net.State (DealerSide C)) :
    (fun p => (p.1, flatStateOf keys G p.2)) <$>
        (dealerMainImpl aes D K circuits settings ceremonies A top init dealt seeds keys
          (.inr (.inl (.inr (.inl (.corrupt i)))))).run s =
      (flatForgerImpl aes D K circuits settings ceremonies top data seeds keys A
        (.inr (.inl (.inr (.inl (.corrupt i)))))).run (flatStateOf keys G s) := by
  rw [dealerMainImpl_request_run]
  simp only [flatForgerImpl, pairStateImpl, StateT.run_mk, univForgerImpl, StateT.run_bind,
    StateT.run_get, pure_bind, StateT.run_lift, signUniv, dealerRequests, requestGuard]
  simp only [↓reduceIte, map_pure]
  rfl

/-- The top requests of the universal forger under the guard of the dealer. -/
private theorem topUniv_eq {σ : Type} (s : CeremonyState C σ Unit) (r : TopRequest C) :
    topUniv D s r = if topGuard D s.held.public r then
      liftM ((UnivSpec C).query (.inr (.inr r))) else pure (noTopAnswer r) := by
  cases r <;> simp only [topUniv, topGuard, noTopAnswer] <;> split_ifs with hc <;> simp only [hc, and_self, ↓reduceIte]

/-- **A top request has one law on the two handlers** when the forger state has the public part
of the dealer state, and the cache of the dealer misses or holds the eager tree, which a miss builds
in each good world. -/
private theorem dealerMainImpl_flat_top (A : DkgForger HashSpec C E) (top : GenTree)
    (init : DealerSide C) (dealt seeds : C.Term → Seed) (keys : C.Party → Option (Tsig.Keys C))
    (data : Dealt C) (eager : Fin (2 ^ LAYER_HEIGHT) → Option (Option Tsig.BottomTree))
    (prefixL prefixR : QueryLog (Tsig.OperatorSpec C)) (r : TopRequest C)
    (s : CeremonyState C A.net.State (DealerSide C)) {good : World HashSpec C → Prop}
    (hpub : (forgerStateOf keys s).held.public = s.held.public)
    (tree : Option Tsig.BottomTree) (heager : eager (topRequestTree r) = some tree)
    (hcache : s.aux.1.trees (topRequestTree r) = none ∨ s.aux.1.trees (topRequestTree r) = some tree)
    (settled : s.aux.1.trees (topRequestTree r) = none → ∀ w, good w →
      Settled w (Tsig.bottomTree (hiddenHash (romHash C aes) D).toHash s.aux.1.dealer.publicParam
        s.aux.1.dealer.seeds s.aux.1.dealer.top (topRequestTree r)) tree) :
    LawEq good ((fun p => (p.1, flatStateOf keys (dealtSideOf eager prefixL prefixR) p.2)) <$>
        (dealerMainImpl aes D K circuits settings ceremonies A top init dealt seeds keys
          (.inr (.inl (.inr (.inr r))))).run s)
      ((flatForgerImpl aes D K circuits settings ceremonies top data seeds keys A
        (.inr (.inl (.inr (.inr r))))).run
        (flatStateOf keys (dealtSideOf eager prefixL prefixR) s)) := by
  rw [dealerMainImpl_topRequest_run, flatStateOf]
  simp only [flatForgerImpl, pairStateImpl, StateT.run_mk, univForgerImpl, StateT.run_bind,
    StateT.run_get, pure_bind, StateT.run_lift, topUniv_eq, hpub, dealerRequests]
  by_cases h : topGuard D s.held.public r
  · simp only [h, ↓reduceIte, simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind,
      StateT.run_pure, dealtSide, streamSideImpl, StateT.run_mk, writerStateImpl, dealtOperators,
      QueryImpl.add_apply_inr, WriterT.run_liftM, liftStreams_map, map_bind, bind_map_left,
      Functor.map_map, map_pure, List.empty_eq, List.append_nil]
    rw [show (dealtSideOf eager prefixL prefixR s.aux).1 = { s.aux.1 with trees := eager } from rfl,
      liftStreams_topAnswer aes D]
    let g : TopSessionSpec C r × Tsig.SignerState C → TopSessionSpec C r ×
          (CeremonyState C A.net.State Unit × (Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C))) :=
      fun a => (a.1, forgerStateOf keys s, a.2, (dealtSideOf eager prefixL prefixR s.aux).2)
    refine (LawEq.of_eq ?_).trans ((LawEq.map_left (topAnswer_lawEq_eager
      (hiddenHash (romHash C aes) D).toHash D top s.aux.1 eager r tree heager hcache settled) g).trans
      (LawEq.of_eq ?_))
    · rw [Functor.map_map]
      rfl
    · rw [map_eq_bind_pure_comp]
      rfl
  · simp only [h, ↓reduceIte, map_pure]
    exact LawEq.of_eq rfl

/-- **Agreement of dealer and forger states**. The public state agrees, the dealer log extends
its prefix, its cached trees agree with the eager trees, and the eager trees and opened
randomizers are settled. -/
structure DealtSideAgrees {σ : Type} (keys : C.Party → Option (Tsig.Keys C))
    (trees : Fin (2 ^ LAYER_HEIGHT) → Option Tsig.BottomTree) (opened : Fin (2 ^ LAYER_HEIGHT) → Digest)
    (prefixL : QueryLog (Tsig.OperatorSpec C)) (s : CeremonyState C σ (DealerSide C))
    (w : World HashSpec C) : Prop where
  pub : (forgerStateOf keys s).held.public = s.held.public
  log : prefixL.length ≤ s.aux.2.length
  cache : ∀ b, s.aux.1.trees b = none ∨ s.aux.1.trees b = some (trees b)
  built : ∀ b, Settled w (Tsig.bottomTree (hiddenHash (romHash C aes) D).toHash
    s.aux.1.dealer.publicParam s.aux.1.dealer.seeds s.aux.1.dealer.top b) (trees b)
  opened : ∀ b, Settled w (Tsig.F (hiddenHash (romHash C aes) D).toHash s.aux.1.dealer.seeds
    (.randomizer .top (UInt32.ofNat b.val))) (opened b)

/-- A request of the signing has one law on the two handlers from each state whose good worlds
agree with the forger state. -/
private theorem dealerMainImpl_flat_request (A : DkgForger HashSpec C E) (top : GenTree)
    (init : DealerSide C) (dealt seeds : C.Term → Seed) (keys : C.Party → Option (Tsig.Keys C))
    (data : Dealt C) (trees : Fin (2 ^ LAYER_HEIGHT) → Option Tsig.BottomTree)
    (opened : Fin (2 ^ LAYER_HEIGHT) → Digest) (prefixL prefixR : QueryLog (Tsig.OperatorSpec C))
    (good : CeremonyState C A.net.State (DealerSide C) → World HashSpec C → Prop)
    (hbottom : ∀ b, data.bottom b = (trees b).map (·, opened b))
    (agrees : ∀ s w, good s w → DealtSideAgrees aes D keys trees opened prefixL s w)
    (r : Tsig.Request C) (s : CeremonyState C A.net.State (DealerSide C)) :
    LawEq (good s) ((fun p => (p.1, flatStateOf keys
        (dealtSideOf (fun b => some (trees b)) prefixL prefixR) p.2)) <$>
        (dealerMainImpl aes D K circuits settings ceremonies A top init dealt seeds keys
          (.inr (.inl (.inr (.inl r))))).run s)
      ((flatForgerImpl aes D K circuits settings ceremonies top data seeds keys A
        (.inr (.inl (.inr (.inl r))))).run
        (flatStateOf keys (dealtSideOf (fun b => some (trees b)) prefixL prefixR) s)) := by
  intro β k w q hw
  have a := agrees s w hw
  cases r with
  | corrupt i =>
    exact LawEq.of_eq (dealerMainImpl_flat_corrupt aes D K circuits settings ceremonies A top init
      dealt seeds keys data _ i s) β k w q hw
  | tree b =>
    exact dealerMainImpl_flat_tree aes D K circuits settings ceremonies A top init dealt seeds keys
      data _ prefixL prefixR b s a.pub a.log (trees b) (opened b) rfl (a.cache b)
      (fun _ w' hw' => (agrees s w' hw').built b) (fun w' hw' => (agrees s w' hw').opened b)
      (hbottom b) β k w q hw
  | round1 i J leafIndex message =>
    exact LawEq.of_eq (dealerMainImpl_flat_round1 aes D K circuits settings ceremonies A top init
      dealt seeds keys data _ prefixL prefixR i J leafIndex message s a.pub a.log) β k w q hw
  | round2 i J leafIndex message parts =>
    exact dealerMainImpl_flat_round2 aes D K circuits settings ceremonies A top init dealt seeds keys
      data _ prefixL prefixR i J leafIndex message parts s a.pub a.log (trees _) rfl (a.cache _)
      (fun _ w' hw' => (agrees s w' hw').built _) β k w q hw

/-- A request of a top session has one law on the two handlers from each state whose good
worlds agree with the forger state. -/
private theorem dealerMainImpl_flat_topRequest (A : DkgForger HashSpec C E) (top : GenTree)
    (init : DealerSide C) (dealt seeds : C.Term → Seed) (keys : C.Party → Option (Tsig.Keys C))
    (data : Dealt C) (trees : Fin (2 ^ LAYER_HEIGHT) → Option Tsig.BottomTree)
    (opened : Fin (2 ^ LAYER_HEIGHT) → Digest) (prefixL prefixR : QueryLog (Tsig.OperatorSpec C))
    (good : CeremonyState C A.net.State (DealerSide C) → World HashSpec C → Prop)
    (agrees : ∀ s w, good s w → DealtSideAgrees aes D keys trees opened prefixL s w)
    (r : TopRequest C) (s : CeremonyState C A.net.State (DealerSide C)) :
    LawEq (good s) ((fun p => (p.1, flatStateOf keys
        (dealtSideOf (fun b => some (trees b)) prefixL prefixR) p.2)) <$>
        (dealerMainImpl aes D K circuits settings ceremonies A top init dealt seeds keys
          (.inr (.inl (.inr (.inr r))))).run s)
      ((flatForgerImpl aes D K circuits settings ceremonies top data seeds keys A
        (.inr (.inl (.inr (.inr r))))).run
        (flatStateOf keys (dealtSideOf (fun b => some (trees b)) prefixL prefixR) s)) := by
  intro β k w q hw
  have a := agrees s w hw
  exact dealerMainImpl_flat_top aes D K circuits settings ceremonies A top init dealt seeds keys data
    _ prefixL prefixR r s a.pub (trees _) rfl (a.cache _)
    (fun _ w' hw' => (agrees s w' hw').built _) β k w q hw

/-- The hybrid of `simulateQ_dealerMainImpl_lawEq_flat` with the request steps from the
agreement of the states. -/
theorem simulateQ_dealerMainImpl_lawEq_dealtSide (A : DkgForger HashSpec C E) (top : GenTree)
    (init : DealerSide C) (dealt seeds : C.Term → Seed) (keys held : C.Party → Option (Tsig.Keys C))
    (data : Dealt C) (trees : Fin (2 ^ LAYER_HEIGHT) → Option Tsig.BottomTree)
    (opened : Fin (2 ^ LAYER_HEIGHT) → Digest) (prefixL prefixR : QueryLog (Tsig.OperatorSpec C))
    (good : CeremonyState C A.net.State (DealerSide C) → World HashSpec C → Prop)
    (up : ∀ s w w', good s w → w ≤ w' → good s w')
    (reference : Tree → GenTree) (hdata : ∀ tree, data.tree tree = some (reference tree))
    (settledProgram : ∀ s w tree, good s w → Settled w (dealerTree
      (hiddenHash (romHash C aes) D).toHash (gameParam D keys) dealt tree) (reference tree))
    (settledHeld : ∀ s w tree, good s w → Settled w (dealerTree
      (hiddenHash (romHash C aes) D).toHash (gameParam D held) (gameSeeds D held) tree)
      (reference tree))
    (hparam : ∀ i, (held i).map (·.publicParam) = (keys i).map (·.publicParam))
    (hheld : ∀ s w, good s w → s.held.keys = held)
    (hbottom : ∀ b, data.bottom b = (trees b).map (·, opened b))
    (agrees : ∀ s w, good s w → DealtSideAgrees aes D keys trees opened prefixL s w)
    (keep : ∀ q s w, good s w → ∀ p ∈ support ((simulateQ worldImpl
      ((dealerMainImpl aes D K circuits settings ceremonies A top init dealt seeds keys q).run s)).run
        w), good p.1.2 p.2)
    {α : Type} (oa : OracleComp ((unifSpec + HashSpec) +
      ((CeremonySpec C + (Tsig.OperatorSpec C + TopSessionSpec C)) + StateSpec A.net.State)) α)
    (s : CeremonyState C A.net.State (DealerSide C)) :
    LawEq (good s) ((fun p => (p.1, flatStateOf keys
        (dealtSideOf (fun b => some (trees b)) prefixL prefixR) p.2)) <$>
        (simulateQ (dealerMainImpl aes D K circuits settings ceremonies A top init dealt seeds keys)
          oa).run s)
      ((simulateQ (flatForgerImpl aes D K circuits settings ceremonies top data seeds keys A) oa).run
        (flatStateOf keys (dealtSideOf (fun b => some (trees b)) prefixL prefixR) s)) :=
  simulateQ_dealerMainImpl_lawEq_flat aes D K circuits settings ceremonies A top init dealt seeds keys
    held data _ good up reference hdata settledProgram settledHeld hparam hheld
    (dealerMainImpl_flat_request aes D K circuits settings ceremonies A top init dealt seeds keys data
      trees opened prefixL prefixR good hbottom agrees)
    (dealerMainImpl_flat_topRequest aes D K circuits settings ceremonies A top init dealt seeds keys
      data trees opened prefixL prefixR good agrees)
    keep oa s

end Flat2

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing
