module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Shares.Uniform

/-!
# The simulated body and the real body never read the pad cells

The hash `TopParts.padKilled` answers each call at a pad cell by `0` and agrees with `namedOver` off
the pad cells.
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

section Congr

variable {m : Type → Type} [Monad m]

/-- **Two hashes that agree off the pad cells** have one `lanes`, one `prf`, and one `mask` at each
cell that is no pad cell. -/
private def AgreeOffPad (hash hash' : Tsig.Hash C m) : Prop :=
  hash.lanes = hash'.lanes ∧ hash.prf = hash'.prf ∧
    ∀ key x message J, ¬ IsPadKeyCell (C := C) (.inr (x, message, J)) →
      hash.mask key x message J = hash'.mask key x message J

variable {hash hash' : Tsig.Hash C m}

private theorem F_congr_offPad (h : AgreeOffPad hash hash') (seeds : C.Term → Seed) (x : Tsig.Point) :
    Tsig.F hash seeds x = Tsig.F hash' seeds x := by
  simp only [Tsig.F, h.2.1]

private theorem bottomTree_congr_offPad (h : AgreeOffPad hash hash') (publicParam : PublicParam)
    (seeds : C.Term → Seed) (top : Tsig.TopTree) (b : Fin (2 ^ LAYER_HEIGHT)) :
    Tsig.bottomTree hash publicParam seeds top b = Tsig.bottomTree hash' publicParam seeds top b := by
  obtain ⟨hl, hp, -⟩ := h
  cases hash; cases hash'
  dsimp only at hl hp
  subst hl hp
  rfl

private theorem topTree_congr_offPad (h : AgreeOffPad hash hash') (publicParam : PublicParam)
    (seeds : C.Term → Seed) : Tsig.topTree hash publicParam seeds = Tsig.topTree hash' publicParam seeds := by
  obtain ⟨hl, hp, -⟩ := h
  cases hash; cases hash'
  dsimp only at hl hp
  subst hl hp
  rfl

private theorem topCodeword_congr_offPad (h : AgreeOffPad hash hash') (publicParam : PublicParam) (e : UInt32)
    (root ρ : Digest) : topCodeword hash publicParam e root ρ = topCodeword hash' publicParam e root ρ := by
  obtain ⟨hl, hp, -⟩ := h
  cases hash; cases hash'
  dsimp only at hl hp
  subst hl hp
  rfl

private theorem dealerTree_congr_offPad (h : AgreeOffPad hash hash') (publicParam : PublicParam)
    (seeds : C.Term → Seed) (tree : Tree) :
    dealerTree hash publicParam seeds tree = dealerTree hash' publicParam seeds tree := by
  obtain ⟨hl, hp, -⟩ := h
  cases hash; cases hash'
  dsimp only at hl hp
  subst hl hp
  rfl

private theorem eval_congr_offPad (h : AgreeOffPad hash hash') (keys : Tsig.Keys C) (i : C.Party)
    (J : C.Quorum) (x : Tsig.Point) (message : Message)
    (hx : ¬ IsPadKeyCell (C := C) (.inr (x, message, J))) :
    Tsig.eval hash keys i J x message = Tsig.eval hash' keys i J x message := by
  have e : ∀ key, hash.mask key x message J = hash'.mask key x message J := fun key => h.2.2 key x message J hx
  simp only [Tsig.eval, e, h.2.1]

private theorem answer_congr_offPad (h : AgreeOffPad hash hash') (st : Tsig.SignerState C)
    (request : Tsig.Request C) : Tsig.answer hash st request = Tsig.answer hash' st request := by
  have hE : ∀ keys i J x message, ¬ IsTopPoint x →
      Tsig.eval hash keys i J x message = Tsig.eval hash' keys i J x message :=
    fun keys i J x message hx => eval_congr_offPad h keys i J x message fun hp => hx hp.1
  have hF := F_congr_offPad h
  have hB := bottomTree_congr_offPad h
  cases hash
  cases hash'
  obtain ⟨hl, hp, -⟩ := h
  dsimp only at hl hp
  subst hl hp
  cases request <;>
    simp (disch := simp [IsTopPoint]) only [Tsig.answer, Tsig.bottomOnce, Tsig.signRound2,
      Tsig.signCodeword, Tsig.commitment, hB, hE, hF]

end Congr

private theorem checkForgery_congr_offPad {ι : Type} {hs : OracleSpec ι} {hash hash' : Tsig.Hash C (OracleComp (unifSpec + hs))}
    (h : AgreeOffPad hash hash') (out : Tsig.PublicOutput)
    (st : Tsig.SignerState C) (y : Tsig.Forgery × QueryLog (Tsig.OperatorSpec C)) :
    Tsig.checkForgery (Tsig.scheme C hash) out st y = Tsig.checkForgery (Tsig.scheme C hash') out st y := by
  obtain ⟨hl, hp, -⟩ := h
  cases hash; cases hash'
  dsimp only at hl hp
  subst hl hp
  rfl

variable (D : Coalition C)

/-- The calls of `DeriveOverSpec`, with each call at a pad cell answered by `0`. -/
private def padKillImpl :
    QueryImpl (DeriveOverSpec (TopX C D)) (OracleComp (DeriveOverSpec (TopX C D))) := fun t =>
  match t with
  | .inl n => query (spec := DeriveOverSpec (TopX C D)) (.inl n)
  | .inr (.inl b) => query (spec := DeriveOverSpec (TopX C D)) (.inr (.inl b))
  | .inr (.inr x) => if IsPadKeyCell x.2 then pure (0 : HashOutput)
      else query (spec := DeriveOverSpec (TopX C D)) (.inr (.inr x))

variable {D}

private theorem noPadRead_simulateQ_kill {α : Type} (oa : OracleComp (DeriveOverSpec (TopX C D)) α) :
    NoPadRead D (simulateQ (padKillImpl D) oa) := by
  refine isQueryBoundP_simulateQ_of_step _ (fun _ => False) _ (fun t => ?_) oa 0
    (@isQueryBoundP_of_forall_not _ _ _ (fun _ => False) (fun _ => Classical.propDecidable _)
      (fun _ h => h) oa)
  simp only [ite_false]
  rcases t with n | b | x
  · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim
  · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim
  · simp only [padKillImpl]
    split
    · exact isQueryBoundP_pure _ _ _
    · rename_i hx
      exact (isQueryBoundP_query_iff _ _ _).2 fun h => (hx h).elim

private theorem simulateQ_padKill_eq {α : Type} (oa : OracleComp (DeriveOverSpec (TopX C D)) α)
    (h : NoPadRead D oa) : simulateQ (padKillImpl D) oa = oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rw [NoPadRead, isQueryBoundP_query_bind_iff] at h
    have ht : ¬ IsPadCall D t := h.1.resolve_right (lt_irrefl 0)
    have hk : ∀ u, NoPadRead D (k u) := fun u => show IsQueryBoundP _ _ 0 by simpa [ht] using h.2 u
    have e : padKillImpl D t = liftM ((DeriveOverSpec (TopX C D)).query t) := by
      rcases t with n | b | x
      · rfl
      · rfl
      · have hx : ¬ IsPadKeyCell x.2 := ht
        simp only [padKillImpl, hx, ite_false]
        rfl
    rw [simulateQ_query_bind]
    simp only [OracleQuery.input_query, OracleQuery.cont_query]
    rw [e]
    simp only [ih _ (hk _)]
    rfl

private theorem noPadRead_pure {α : Type} (a : α) : NoPadRead D (pure a : OracleComp (DeriveOverSpec (TopX C D)) α) :=
  isQueryBoundP_pure _ _ _

private theorem noPadRead_map_iff {α β : Type} (oa : OracleComp (DeriveOverSpec (TopX C D)) α)
    (f : α → β) : NoPadRead D (f <$> oa) ↔ NoPadRead D oa :=
  isQueryBoundP_map_iff _ _ _

private theorem noPadRead_bind {α β : Type} {oa : OracleComp (DeriveOverSpec (TopX C D)) α}
    {ob : α → OracleComp (DeriveOverSpec (TopX C D)) β} (h : NoPadRead D oa)
    (h' : ∀ a ∈ support oa, NoPadRead D (ob a)) : NoPadRead D (oa >>= ob) :=
  (isQueryBoundP_bind h h').mono le_rfl

variable (u : {n : KeyName C // Hidden D n} → Seed)

private theorem named_byte_noPad (b : HashInput) :
    NoPadRead D (simulateQ deriveBackImpl (simulateQ (liftDerive (X := TopX C D))
      (liftM (liftM (HashSpec.query b) : OracleComp HashSpec _) : OracleComp (unifSpec + HashSpec) _))) := by
  rw [NoPadRead, named_byte_eq]
  exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim

private theorem namedOver_lanes_noPad (x : Array UInt64) : NoPadRead D ((namedOver D u).lanes x) := by
  simp only [namedOver, namedTsig, Mpc.mapHash, Reduction.MapMonad.mapHash, Tsig.romHash,
    Tsig.Hash.ofBytes, EthLib.Cryptography.HashSig.queryLanes, EthLib.Cryptography.HashSig.oracleHash,
    simulateQ_map]
  exact named_byte_noPad _

private theorem namedOver_prf_noPad (seed : Seed) (x : Tsig.Point) : NoPadRead D ((namedOver D u).prf seed x) := by
  unfold NoPadRead
  change IsQueryBoundP (simulateQ deriveBackImpl ((namedTsig D u).prf seed x)) _ 0
  cases h : topPlaceName D u seed with
  | none =>
    have e : (namedTsig D u).prf seed x =
        simulateQ (liftDerive (X := TopX C D)) ((Tsig.romHash C).prf seed x) := by
      simp only [namedTsig, h]
      rfl
    rw [e]
    simp only [Tsig.romHash, Tsig.Hash.ofBytes, simulateQ_map, isQueryBoundP_map_iff]
    exact named_byte_noPad _
  | some n =>
    simp only [namedTsig, h, hiddenBytes, simulateQ_map, isQueryBoundP_map_iff]
    exact (isQueryBoundP_query_iff _ _ _).2 fun hm => (hm : False).elim

private theorem namedOver_mask_noPad (key : Seed) (x : Tsig.Point) (message : Message) (J : C.Quorum)
    (hx : ¬ IsPadKeyCell (C := C) (.inr (x, message, J))) :
    NoPadRead D ((namedOver D u).mask key x message J) := by
  unfold NoPadRead
  change IsQueryBoundP (simulateQ deriveBackImpl ((namedTsig D u).mask key x message J)) _ 0
  cases h : topPlaceName D u key with
  | none =>
    have e : (namedTsig D u).mask key x message J =
        simulateQ (liftDerive (X := TopX C D)) ((Tsig.romHash C).mask key x message J) := by
      simp only [namedTsig, h]
      rfl
    rw [e]
    simp only [Tsig.romHash, Tsig.Hash.ofBytes, simulateQ_map, isQueryBoundP_map_iff]
    exact named_byte_noPad _
  | some n =>
    simp only [namedTsig, h, hiddenBytes, simulateQ_map, isQueryBoundP_map_iff]
    exact (isQueryBoundP_query_iff _ _ _).2 fun hm => (hx hm).elim

variable (D) in
/-- `namedOver` with each call at a pad cell answered by `0`. -/
private def padKilled : Tsig.Hash C (OracleComp (DeriveOverSpec (TopX C D))) :=
  Reduction.MapMonad.mapHash (simulateQ (padKillImpl D)) (namedOver D u)

private theorem agreeOffPad_padKilled : AgreeOffPad (namedOver D u) (padKilled D u) := by
  refine ⟨funext fun x => ?_, funext fun seed => funext fun x => ?_, fun key x message J hx => ?_⟩
  · exact (simulateQ_padKill_eq _ (namedOver_lanes_noPad u x)).symm
  · exact (simulateQ_padKill_eq _ (namedOver_prf_noPad u seed x)).symm
  · exact (simulateQ_padKill_eq _ (namedOver_mask_noPad u key x message J hx)).symm

/-- **A piece with one value on `namedOver` and on `padKilled` never reads the pad cells**, if its
image under the answers of `padKilled` is the piece on `padKilled`. -/
private theorem noPadRead_of_killed {α : Type} (f : Tsig.Hash C (OracleComp (DeriveOverSpec (TopX C D))) →
      OracleComp (DeriveOverSpec (TopX C D)) α)
    (hcongr : f (namedOver D u) = f (padKilled D u))
    (hmap : simulateQ (padKillImpl D) (f (namedOver D u)) = f (padKilled D u)) :
    NoPadRead D (f (namedOver D u)) := by
  rw [hcongr, ← hmap]
  exact noPadRead_simulateQ_kill _

/-- The message of the cells of `lazyPart` is no root message, so the protocol reads none of
these cells. -/
private theorem rootMessage_ne_padMessage (root : Digest) :
    rootMessage root ≠ (⟨0, 0, 1, 0⟩ : Message) := by
  intro h
  simp only [rootMessage] at h
  injection h with _ _ h2
  exact absurd h2 (by decide)

section Pieces

variable (u : {n : KeyName C // Hidden D n} → Seed)

private theorem namedOver_F_noPad (seeds : C.Term → Seed) (x : Tsig.Point) :
    NoPadRead D (Tsig.F (namedOver D u) seeds x) :=
  noPadRead_of_killed u (fun hash => Tsig.F hash seeds x) (F_congr_offPad (agreeOffPad_padKilled u) seeds x)
    (Reduction.MapMonad.F_map_monad (simulateQ (padKillImpl D)) (simulateQ_pure _) (simulateQ_bind _) _ seeds x)

private theorem namedOver_topTree_noPad (publicParam : PublicParam) (seeds : C.Term → Seed) :
    NoPadRead D (Tsig.topTree (namedOver D u) publicParam seeds) :=
  noPadRead_of_killed u (fun hash => Tsig.topTree hash publicParam seeds)
    (topTree_congr_offPad (agreeOffPad_padKilled u) _ _)
    (Reduction.MapMonad.topTree_map_monad (simulateQ (padKillImpl D)) (simulateQ_pure _) (simulateQ_bind _) _ _ _)

private theorem namedOver_dealerTree_noPad (publicParam : PublicParam) (seeds : C.Term → Seed) (tree : Tree) :
    NoPadRead D (dealerTree (namedOver D u) publicParam seeds tree) :=
  noPadRead_of_killed u (fun hash => dealerTree hash publicParam seeds tree)
    (dealerTree_congr_offPad (agreeOffPad_padKilled u) _ _ _)
    (dealerTree_map (simulateQ (padKillImpl D)) (simulateQ_pure _) (simulateQ_bind _) _ _ _ _)

private theorem namedOver_bottomOnce_noPad (st : Tsig.SignerState C) (b : Fin (2 ^ LAYER_HEIGHT)) :
    NoPadRead D (Tsig.bottomOnce (namedOver D u) st b) :=
  noPadRead_of_killed u (fun hash => Tsig.bottomOnce hash st b)
    (by simp only [Tsig.bottomOnce, bottomTree_congr_offPad (agreeOffPad_padKilled u)])
    (Reduction.MapMonad.bottomOnce_map_monad (simulateQ (padKillImpl D)) (simulateQ_pure _)
      (simulateQ_bind _) _ st b)

private theorem namedOver_answer_noPad (st : Tsig.SignerState C) (request : Tsig.Request C) :
    NoPadRead D (Tsig.answer (namedOver D u) st request) :=
  noPadRead_of_killed u (fun hash => Tsig.answer hash st request)
    (answer_congr_offPad (agreeOffPad_padKilled u) st request)
    (Reduction.MapMonad.answer_map_monad (simulateQ (padKillImpl D)) (simulateQ_pure _)
      (simulateQ_bind _) _ st request)

private theorem namedOver_commitmentAt_noPad (publicParam : PublicParam) (layer : Layer) (e : UInt32)
    (ρ : Digest) : NoPadRead D (commitmentAt (namedOver D u) publicParam layer e ρ) :=
  noPadRead_of_killed u (fun hash => commitmentAt hash publicParam layer e ρ)
    (by simp only [commitmentAt, (agreeOffPad_padKilled u).1])
    (commitmentAt_map (simulateQ (padKillImpl D)) (simulateQ_pure _) (simulateQ_bind _) _
      publicParam layer e ρ)

private theorem namedOver_realTopSearch_noPad (st : Tsig.SignerState C) (b : Fin (2 ^ LAYER_HEIGHT))
    (tree : Tsig.BottomTree) (ρ : Digest) : NoPadRead D (realTopSearch (namedOver D u) st b tree ρ) :=
  noPadRead_of_killed u (fun hash => realTopSearch hash st b tree ρ)
    (topCodeword_congr_offPad (agreeOffPad_padKilled u) _ _ _ _)
    (topCodeword_map_monad (simulateQ (padKillImpl D)) (simulateQ_pure _) (simulateQ_bind _) _ _ _ _ _)

private theorem namedOver_checkForgery_noPad (out : Tsig.PublicOutput) (st : Tsig.SignerState C)
    (y : Tsig.Forgery × QueryLog (Tsig.OperatorSpec C)) :
    NoPadRead D (Tsig.checkForgery (Tsig.scheme C (namedOver D u)) out st y) :=
  noPadRead_of_killed u (fun hash => Tsig.checkForgery (Tsig.scheme C hash) out st y)
    (checkForgery_congr_offPad (agreeOffPad_padKilled u) out st y)
    (checkForgery_map (padKillImpl D) _ out st y)

/-- The parts at a cell that is no pad cell never read the pad cells. -/
private theorem namedOver_eval_noPad (keys : Tsig.Keys C) (i : C.Party) (J : C.Quorum) (x : Tsig.Point)
    (message : Message) (hx : ¬ IsPadKeyCell (C := C) (.inr (x, message, J))) :
    NoPadRead D (Tsig.eval (namedOver D u) keys i J x message) := by
  unfold Tsig.eval
  exact noPadRead_bind (isQueryBoundP_mapM_zero_of_mem _ _ fun T _ => namedOver_prf_noPad u _ _) fun _ _ =>
    noPadRead_bind (isQueryBoundP_mapM_zero_of_mem _ _ fun j _ => namedOver_mask_noPad u _ _ _ _ hx)
      fun _ _ => noPadRead_pure _

private theorem namedOver_coalitionParts_noPad (corrupt : C.Party → Option (Tsig.Keys C)) (J : C.Quorum)
    (root : Digest) (x : Tsig.Point) :
    NoPadRead D (coalitionParts (namedOver D u) D corrupt J root x) := by
  unfold coalitionParts
  refine isQueryBoundP_mapM_zero_of_mem _ _ fun j _ => ?_
  split
  · exact namedOver_eval_noPad u _ _ _ _ _ fun h => rootMessage_ne_padMessage root h.2
  · exact noPadRead_pure _

private theorem namedOver_simPart_noPad (pads : CellPadIndex C → Digest) (st : Tsig.SignerState C) (i : C.Party)
    (J : C.Quorum) (b : Fin (2 ^ LAYER_HEIGHT)) (tree : Tsig.BottomTree) (x : Tsig.Point) :
    NoPadRead D (simPart (namedOver D u) D pads st i J b tree x) := by
  have hideal : NoPadRead D (idealTopPart (namedOver D u) D pads (dealerTarget (namedOver D u)) st i J b tree x) := by
    unfold idealTopPart dealerTarget
    refine noPadRead_bind (namedOver_F_noPad u _ _) fun _ _ => ?_
    unfold topSimulatedPart
    split
    · exact noPadRead_pure _
    · split
      · exact noPadRead_bind (namedOver_coalitionParts_noPad u _ _ _ _) fun _ _ => noPadRead_pure _
      · exact noPadRead_pure _
  unfold simPart
  split
  · split
    · exact hideal
    · exact noPadRead_pure _
  · exact hideal

private theorem namedOver_bindingEventOver_noPad
    {evalPart : Tsig.Point → OracleComp (DeriveOverSpec (TopX C D)) Digest}
    (he : ∀ x, NoPadRead D (evalPart x)) (publicParam : PublicParam) (J : C.Quorum)
    (i : C.Party) (top : GenTree) (b : Fin (2 ^ LAYER_HEIGHT)) (parts : C.Party → Digest) (ρ : Digest) :
    NoPadRead D (bindingEventOver (namedOver D u) evalPart publicParam J i top b parts ρ) := by
  unfold bindingEventOver
  exact noPadRead_bind (he _) fun _ _ =>
    noPadRead_bind (namedOver_commitmentAt_noPad u _ _ _ _) fun _ _ => noPadRead_pure _

private theorem namedOver_topSignRound2_noPad
    {evalPart : Tsig.Point → OracleComp (DeriveOverSpec (TopX C D)) Digest}
    {search : Digest → OracleComp (DeriveOverSpec (TopX C D)) (Option (Randomizer × Vector (Fin CHAIN_LENGTH) V))}
    (he : ∀ x, NoPadRead D (evalPart x)) (hsearch : ∀ ρ, NoPadRead D (search ρ))
    (publicParam : PublicParam) (J : C.Quorum) (i : C.Party) (top : GenTree)
    (b : Fin (2 ^ LAYER_HEIGHT)) (parts : C.Party → Digest) :
    NoPadRead D (topSignRound2 (namedOver D u) evalPart search publicParam J i top b parts) := by
  unfold topSignRound2
  refine noPadRead_bind (he _) fun _ _ => ?_
  dsimp only
  refine noPadRead_bind (namedOver_commitmentAt_noPad u _ _ _ _) fun _ _ => ?_
  split
  · exact noPadRead_pure _
  · refine noPadRead_bind (hsearch _) fun r _ => ?_
    rcases r with _ | ⟨_, x⟩
    · exact noPadRead_pure _
    · refine noPadRead_bind (ofFnInOrder_isQueryBoundP_zero _ _ fun l => ?_) fun _ _ =>
        noPadRead_pure _
      split
      · exact isQueryBoundP_map_of _ (he _)
      · exact isQueryBoundP_pure _ _ _

/-- **The answer of a top session never reads the pad cells** when its parts never read them. -/
private theorem namedOver_topFlagAnswerOver_noPad
    {part : Tsig.SignerState C → C.Party → C.Quorum → Fin (2 ^ LAYER_HEIGHT) → Tsig.BottomTree →
      Tsig.Point → OracleComp (DeriveOverSpec (TopX C D)) Digest}
    (hpart : ∀ st i J b tree x, NoPadRead D (part st i J b tree x)) (top : GenTree)
    (st : Tsig.SignerState C) (request : TopRequest C) :
    NoPadRead D (topFlagAnswerOver (namedOver D u) D part (realTopSearch (namedOver D u)) top st request) := by
  cases request with
  | round1 i J b =>
    dsimp only [topFlagAnswerOver]
    refine (noPadRead_map_iff _ _).2 ?_
    dsimp only [topAnswerWith]
    split
    · exact noPadRead_pure _
    · refine noPadRead_bind (namedOver_bottomOnce_noPad u st b) fun y _ => ?_
      obtain ⟨tree, s⟩ := y
      dsimp only
      split
      · exact noPadRead_pure _
      · exact noPadRead_bind (hpart _ _ _ _ _ _) fun _ _ => noPadRead_pure _
  | round2 i J b parts =>
    dsimp only [topFlagAnswerOver]
    split
    · exact noPadRead_pure _
    · refine noPadRead_bind (namedOver_bottomOnce_noPad u st b) fun y _ => ?_
      obtain ⟨tree, s⟩ := y
      dsimp only
      split
      · exact noPadRead_pure _
      · exact noPadRead_bind (namedOver_F_noPad u _ _) fun _ _ =>
          noPadRead_bind (namedOver_bindingEventOver_noPad u
            (fun _ => hpart _ _ _ _ _ _) _ _ _ _ _ _ _) fun _ _ =>
          noPadRead_bind (namedOver_topSignRound2_noPad u (fun _ => hpart _ _ _ _ _ _)
            (fun _ => namedOver_realTopSearch_noPad u _ _ _ _) _ _ _ _ _ _) fun _ _ =>
          noPadRead_pure _

private theorem namedOver_staticOperators_noPad (request : Tsig.Request C) (st : Tsig.SignerState C) :
    NoPadRead D ((staticOperators (namedOver D u) request).run st).run := by
  have hop : ∀ r, ((Tsig.operatorOracle (Tsig.scheme C (namedOver D u)) r).run st).run =
      (fun result => (result, [⟨r, result.1⟩])) <$> Tsig.answer (namedOver D u) st r := fun _ => rfl
  cases request with
  | corrupt i => exact noPadRead_pure _
  | tree b => exact (hop _).symm ▸ (noPadRead_map_iff _ _).2 (namedOver_answer_noPad u st _)
  | round1 i J leafIndex message =>
    exact (hop _).symm ▸ (noPadRead_map_iff _ _).2 (namedOver_answer_noPad u st _)
  | round2 i J leafIndex message parts =>
    exact (hop _).symm ▸ (noPadRead_map_iff _ _).2 (namedOver_answer_noPad u st _)

end Pieces

/-- **A flag body never reads the pad cells** when its top tree and its parts never read them,
within the quorum encoding limit. -/
private theorem flagCallBodyOver_noPad (hn : C.n ≤ 32) (w : SeedPriv C) (u : {n : KeyName C // Hidden D n} → Seed)
    {α : Type} (makeTop : Tsig.Dealer C → OracleComp (DeriveOverSpec (TopX C D)) (GenTree × α))
    (hmake : ∀ dealer, NoPadRead D (makeTop dealer))
    (part : α → Tsig.SignerState C → C.Party → C.Quorum → Fin (2 ^ LAYER_HEIGHT) → Tsig.BottomTree →
      Tsig.Point → OracleComp (DeriveOverSpec (TopX C D)) Digest)
    (hpart : ∀ a st i J b tree x, NoPadRead D (part a st i J b tree x))
    (B : TopForger HashSpec C) (publicParam : BitVec 128) :
    NoPadRead D (flagCallBodyOver (namedOver D u) D forgerOver makeTop
      (fun a => topFlagAnswerOver (namedOver D u) D (part a) (realTopSearch (namedOver D u))) B publicParam
      (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair) := by
  unfold flagCallBodyOver flagCallRunOver
  refine noPadRead_bind (namedOver_topTree_noPad u _ _) fun top _ => ?_
  refine noPadRead_bind ?_ fun _ _ => noPadRead_pure _
  refine noPadRead_bind (hmake _) fun tv _ => ?_
  obtain ⟨t, values⟩ := tv
  dsimp only
  refine noPadRead_bind ?_ fun y _ => ?_
  · rw [StateT.run_bind, StateT.run_bind, WriterT.run_bind']
    refine noPadRead_bind ?_ fun y hy => ?_
    · rw [run_lift_layers]
      exact (noPadRead_map_iff _ _).2 (quiet_corruptCoalition _ D _).1
    · rw [run_lift_layers, support_map] at hy
      obtain ⟨y₀, hy₀, rfl⟩ := hy
      refine (noPadRead_map_iff _ _).2 ?_
      set ans := topFlagAnswerOver (namedOver D u) D (part values)
        (realTopSearch (namedOver D u)) t with hans
      refine isQueryBoundP_run_layers (p := fun _ => False)
        (callImplOver (namedOver D u) forgerOver ans) (KeysPlaced D u w)
        (fun t' f s hs => callImplOver_keysPlaced hn t _ _ t' f s hs) (fun t ht => (ht : False).elim)
        (fun t' _ f s hs => ?_) _ 0
        (isQueryBoundP_of_forall_not (fun _ h => h) _) _ _ ((namedOver_corruptCoalition _ ⟨rfl, rfl⟩).2 y₀ hy₀)
      rcases t' with (m | t') | request | request
      · have e : (((callImplOver (namedOver D u) forgerOver ans (.inl (.inl m))).run f).run s).run =
            (fun a => (((a, (.inl m :: f.1, f.2)), s), ∅)) <$> forgerOver (X := TopX C D) (.inl m) := by
          simp [callImplOver, StateT.run_monadLift]
        rw [e]
        exact (isQueryBoundP_map_iff _ _ _).2 ((isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim)
      · have e : (((callImplOver (namedOver D u) forgerOver ans (.inl (.inr t'))).run f).run s).run =
            (fun a => (((a, (.inr t' :: f.1, f.2)), s), ∅)) <$> forgerOver (X := TopX C D) (.inr t') := by
          simp [callImplOver, StateT.run_monadLift]
        rw [e]
        exact (isQueryBoundP_map_iff _ _ _).2 ((isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim)
      · rw [show (((callImplOver (namedOver D u) forgerOver ans (.inr (.inl request))).run f).run
            s).run = (((StateT.lift (staticOperators (namedOver D u) request) :
              StateT (List (unifSpec + HashSpec).Domain × Bool) (GameM _ C) _).run f).run s).run from rfl,
          run_lift_layers]
        exact (isQueryBoundP_map_iff _ _ _).2 (namedOver_staticOperators_noPad u request s)
      · have e : (((callImplOver (namedOver D u) forgerOver ans (.inr (.inr request))).run f).run s).run =
            (fun r => (((r.1.1, (f.1, f.2 || r.1.2)), r.2), ∅)) <$> ans s request := by
          simp [callImplOver]
        rw [e, hans]
        exact (isQueryBoundP_map_iff _ _ _).2 (namedOver_topFlagAnswerOver_noPad u (hpart values) t s request)
  · obtain ⟨⟨⟨forgery, calls, bound⟩, st'⟩, log⟩ := y
    dsimp only
    exact noPadRead_bind (namedOver_checkForgery_noPad u _ _ _) fun _ _ => noPadRead_pure _

/-- **The simulated body never reads the pad cells.** -/
private theorem padFrame : PadFrame D := fun hn B publicParam w u _ _ =>
  flagCallBodyOver_noPad hn w u _ (fun _ => noPadRead_bind (namedOver_dealerTree_noPad u _ _ _) fun _ _ =>
    noPadRead_pure _) (fun pads => simPart (namedOver D u) D pads) (fun pads => namedOver_simPart_noPad u pads) B
    publicParam

/-- **The top session claim from `MaskPadsLaw` and the joint identity**, within the quorum
encoding limit. -/
theorem topSessionEmulation_of_maskPadsLaw (Th : HashInput → HashOutput) (hn : C.n ≤ 32)
    (hmask : ∀ D : Coalition C, MaskPadsLaw D Th) (joint : TopJointIdentity (C := C) Th) :
    topSessionEmulation (C := C) Th :=
  topSessionEmulation_of_padFrame Th hn (fun _ => padFrame) hmask joint

end ThresholdLeanXmss.Dkg.TreeGeneration.TopParts
