module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Matching.Swap

/-!
# Computations that avoid the top mask cells

Replacing the threshold values that mask the interior top chain positions preserves these
computations.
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

variable {C : Committee} (D : Coalition C)

/-- A PRF cell at a top mask point. -/
def IsTopMaskCell : KeyCell C → Prop
  | .inl x => IsTopMask x
  | .inr _ => False

/-- **A top mask read** queries the hidden PRF cell of a top mask point. -/
def IsTopMaskCall : (DeriveOverSpec (TopX C D)).Domain → Prop
  | .inr (.inr x) => IsTopMaskCell x.2
  | _ => False

/-- **Absence of top mask reads** means that the computation makes no hidden PRF call at a top
mask point. -/
def NoTopMaskRead {α : Type} (oa : OracleComp (DeriveOverSpec (TopX C D)) α) : Prop :=
  IsQueryBoundP oa (IsTopMaskCall D) 0

variable {D}

/-- Returning a fixed value reads no mask cells. -/
theorem noTopMaskRead_pure {α : Type} (a : α) :
    NoTopMaskRead D (pure a : OracleComp (DeriveOverSpec (TopX C D)) α) :=
  isQueryBoundP_pure _ _ _

/-- A computation followed by a continuation avoids top masks if each reachable part avoids
them. -/
theorem noTopMaskRead_bind {α β : Type} {oa : OracleComp (DeriveOverSpec (TopX C D)) α}
    {ob : α → OracleComp (DeriveOverSpec (TopX C D)) β} (h : NoTopMaskRead D oa)
    (hk : ∀ a ∈ support oa, NoTopMaskRead D (ob a)) : NoTopMaskRead D (oa >>= ob) :=
  (isQueryBoundP_bind h hk).mono le_rfl

/-- Mapping the output preserves and reflects absence of top mask reads. -/
theorem noTopMaskRead_map_iff {α β : Type} (oa : OracleComp (DeriveOverSpec (TopX C D)) α)
    (f : α → β) : NoTopMaskRead D (f <$> oa) ↔ NoTopMaskRead D oa :=
  isQueryBoundP_map_iff _ _ _

private theorem noTopMaskRead_mapM {α β : Type} (f : α → OracleComp (DeriveOverSpec (TopX C D)) β) :
    ∀ l : List α, (∀ a ∈ l, NoTopMaskRead D (f a)) → NoTopMaskRead D (l.mapM f) :=
  isQueryBoundP_mapM_zero_of_mem f

/-- A computation that uses only coins reads no top mask cells. -/
theorem noTopMaskRead_liftM {α : Type} (x : ProbComp α) :
    NoTopMaskRead D (liftM x : OracleComp (DeriveOverSpec (TopX C D)) α) := by
  induction x using OracleComp.inductionOn with
  | pure a => simp [NoTopMaskRead]
  | query_bind t k ih =>
    simp only [liftM_bind]
    exact isQueryBoundP_bind_zero _ _ ((isQueryBoundP_query_iff (spec := DeriveOverSpec (TopX C D)) _
      (.inl t) _).2 fun h => (h : False).elim) fun r => ih r

/-- Each computation makes no call in a predicate that no call meets. -/
theorem isQueryBoundP_of_forall_not {ι α : Type} {spec : OracleSpec ι} {p : ι → Prop} [DecidablePred p]
    (hp : ∀ t, ¬ p t) (oa : OracleComp spec α) : IsQueryBoundP oa p 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact isQueryBoundP_pure _ _ _
  | query_bind t k ih =>
    exact (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl (hp t), fun u => by simpa [hp t] using ih u⟩

section Kill

variable (D) in
/-- The calls of `DeriveOverSpec`, with each call at a top mask cell answered by `0`. -/
def topMaskKillImpl :
    QueryImpl (DeriveOverSpec (TopX C D)) (OracleComp (DeriveOverSpec (TopX C D))) := fun t =>
  match t with
  | .inl n => query (spec := DeriveOverSpec (TopX C D)) (.inl n)
  | .inr (.inl b) => query (spec := DeriveOverSpec (TopX C D)) (.inr (.inl b))
  | .inr (.inr x) => if IsTopMaskCell x.2 then pure (0 : HashOutput)
      else query (spec := DeriveOverSpec (TopX C D)) (.inr (.inr x))

private theorem noTopMaskRead_simulateQ_kill {α : Type} (oa : OracleComp (DeriveOverSpec (TopX C D)) α) :
    NoTopMaskRead D (simulateQ (topMaskKillImpl D) oa) := by
  refine isQueryBoundP_simulateQ_of_step _ (fun _ => False) _ (fun t => ?_) oa 0 (@isQueryBoundP_of_forall_not _ _ _ (fun _ => False) (fun _ => Classical.propDecidable _)
    (fun _ h => h) oa)
  simp only [ite_false]
  rcases t with n | b | x
  · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim
  · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim
  · simp only [topMaskKillImpl]
    split
    · exact isQueryBoundP_pure _ _ _
    · rename_i hx
      exact (isQueryBoundP_query_iff _ _ _).2 fun h => (hx h).elim

private theorem simulateQ_kill_eq {α : Type} (oa : OracleComp (DeriveOverSpec (TopX C D)) α)
    (h : NoTopMaskRead D oa) : simulateQ (topMaskKillImpl D) oa = oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rw [NoTopMaskRead, isQueryBoundP_query_bind_iff] at h
    have ht : ¬ IsTopMaskCall D t := h.1.resolve_right (lt_irrefl 0)
    have hk : ∀ u, NoTopMaskRead D (k u) := fun u => show IsQueryBoundP _ _ 0 by simpa [ht] using h.2 u
    have e : topMaskKillImpl D t = liftM ((DeriveOverSpec (TopX C D)).query t) := by
      rcases t with n | b | x
      · rfl
      · rfl
      · have hx : ¬ IsTopMaskCell x.2 := ht
        simp only [topMaskKillImpl, hx, ite_false]
        rfl
    rw [simulateQ_query_bind]
    simp only [OracleQuery.input_query, OracleQuery.cont_query]
    rw [e]
    simp only [ih _ (hk _)]
    rfl

variable (u : {n : KeyName C // Hidden D n} → Seed)

private theorem named_byte_noTopMask (b : HashInput) :
    NoTopMaskRead D (simulateQ deriveBackImpl (simulateQ (liftDerive (X := TopX C D))
      (liftM (liftM (HashSpec.query b) : OracleComp HashSpec _) : OracleComp (unifSpec + HashSpec) _))) := by
  rw [NoTopMaskRead, named_byte_eq]
  exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim

private theorem namedOver_lanes_noTopMask (x : Array UInt64) : NoTopMaskRead D ((namedOver D u).lanes x) := by
  simp only [namedOver, namedTsig, Mpc.mapHash, Reduction.MapMonad.mapHash, Tsig.romHash,
    Tsig.Hash.ofBytes, EthLib.Cryptography.HashSig.queryLanes, EthLib.Cryptography.HashSig.oracleHash,
    simulateQ_map]
  exact named_byte_noTopMask _

private theorem topPlaceName_some {seed : Seed} {n : {n : KeyName C // Hidden D n}}
    (h : topPlaceName D u seed = some n) : u n = seed := by
  unfold topPlaceName at h
  split at h
  · rename_i hex
    cases h
    exact hex.choose_spec
  · cases h

/-- A PRF call by hidden name is no call at a top mask cell, unless it is at a top mask point
under a placeholder. -/
private theorem namedOver_prf_noTopMask (seed : Seed) (x : Tsig.Point) (hx : IsTopMask x → seed ∉ Set.range u) :
    NoTopMaskRead D ((namedOver D u).prf seed x) := by
  unfold NoTopMaskRead
  change IsQueryBoundP (simulateQ deriveBackImpl ((namedTsig D u).prf seed x)) _ 0
  cases h : topPlaceName D u seed with
  | none =>
    have e : (namedTsig D u).prf seed x =
        simulateQ (liftDerive (X := TopX C D)) ((Tsig.romHash C).prf seed x) := by
      simp only [namedTsig, h]
      rfl
    rw [e]
    simp only [Tsig.romHash, Tsig.Hash.ofBytes, simulateQ_map, isQueryBoundP_map_iff]
    exact named_byte_noTopMask _
  | some n =>
    simp only [namedTsig, h, hiddenBytes, simulateQ_map, isQueryBoundP_map_iff]
    exact (isQueryBoundP_query_iff _ _ _).2 fun hm => (hx hm ⟨n, topPlaceName_some u h⟩).elim

private theorem namedOver_mask_noTopMask (key : Seed) (x : Tsig.Point) (message : Message) (J : C.Quorum) :
    NoTopMaskRead D ((namedOver D u).mask key x message J) := by
  unfold NoTopMaskRead
  change IsQueryBoundP (simulateQ deriveBackImpl ((namedTsig D u).mask key x message J)) _ 0
  cases h : topPlaceName D u key with
  | none =>
    have e : (namedTsig D u).mask key x message J =
        simulateQ (liftDerive (X := TopX C D)) ((Tsig.romHash C).mask key x message J) := by
      simp only [namedTsig, h]
      rfl
    rw [e]
    simp only [Tsig.romHash, Tsig.Hash.ofBytes, simulateQ_map, isQueryBoundP_map_iff]
    exact named_byte_noTopMask _
  | some n =>
    simp only [namedTsig, h, hiddenBytes, simulateQ_map, isQueryBoundP_map_iff]
    exact (isQueryBoundP_query_iff _ _ _).2 fun hm => (hm : False).elim

variable (D) in
/-- `namedOver` with each call at a top mask cell answered by `0`. -/
def topMaskKilled : Tsig.Hash C (OracleComp (DeriveOverSpec (TopX C D))) :=
  Reduction.MapMonad.mapHash (simulateQ (topMaskKillImpl D)) (namedOver D u)

/-- Replacing the top mask answers preserves agreement everywhere else. -/
theorem agreeOffTopMask_topMaskKilled : AgreeOffTopMask (namedOver D u) (topMaskKilled D u) := by
  refine ⟨funext fun x => ?_, funext fun key => funext fun x => funext fun message => funext fun J => ?_,
    fun seed x hx => ?_⟩
  · exact (simulateQ_kill_eq _ (namedOver_lanes_noTopMask u x)).symm
  · exact (simulateQ_kill_eq _ (namedOver_mask_noTopMask u key x message J)).symm
  · exact (simulateQ_kill_eq _ (namedOver_prf_noTopMask u seed x fun h => (hx h).elim)).symm

/-- **A piece that reads no top mask point never reads the top mask cells.** A piece that has one
value on `namedOver` and on `topMaskKilled`, and whose image under the answers of `topMaskKilled`
is the piece on `topMaskKilled`, never reads them. -/
theorem noTopMaskRead_of_killed {α : Type} (f : Tsig.Hash C (OracleComp (DeriveOverSpec (TopX C D))) →
      OracleComp (DeriveOverSpec (TopX C D)) α)
    (hcongr : f (namedOver D u) = f (topMaskKilled D u))
    (hmap : simulateQ (topMaskKillImpl D) (f (namedOver D u)) = f (topMaskKilled D u)) :
    NoTopMaskRead D (f (namedOver D u)) := by
  rw [hcongr, ← hmap]
  exact noTopMaskRead_simulateQ_kill _

end Kill

section Pieces

variable (u : {n : KeyName C // Hidden D n} → Seed)

private theorem namedOver_F_noTopMask (seeds : C.Term → Seed) {x : Tsig.Point} (hx : ¬ IsTopMask x) :
    NoTopMaskRead D (Tsig.F (namedOver D u) seeds x) :=
  noTopMaskRead_of_killed u (fun hash => Tsig.F hash seeds x)
    (F_congr_offTopMask (agreeOffTopMask_topMaskKilled u) seeds hx)
    (Reduction.MapMonad.F_map_monad (simulateQ (topMaskKillImpl D)) (simulateQ_pure _)
      (simulateQ_bind _) _ seeds x)

/-- Computing the threshold value at a randomizer point avoids top mask cells. -/
theorem namedOver_F_randomizer_noTopMask (seeds : C.Term → Seed) (layer : Layer) (e : UInt32) :
    NoTopMaskRead D (Tsig.F (namedOver D u) seeds (.randomizer layer e)) :=
  namedOver_F_noTopMask u seeds (fun h => h)

private theorem namedOver_bottomOnce_noTopMask (st : Tsig.SignerState C) (b : Fin (2 ^ LAYER_HEIGHT)) :
    NoTopMaskRead D (Tsig.bottomOnce (namedOver D u) st b) :=
  noTopMaskRead_of_killed u (fun hash => Tsig.bottomOnce hash st b)
    (by simp only [Tsig.bottomOnce, bottomTree_congr_offTopMask (agreeOffTopMask_topMaskKilled u)])
    (Reduction.MapMonad.bottomOnce_map_monad (simulateQ (topMaskKillImpl D)) (simulateQ_pure _)
      (simulateQ_bind _) _ st b)

private theorem namedOver_answer_noTopMask (st : Tsig.SignerState C) (request : Tsig.Request C) :
    NoTopMaskRead D (Tsig.answer (namedOver D u) st request) :=
  noTopMaskRead_of_killed u (fun hash => Tsig.answer hash st request)
    (answer_congr_offTopMask (agreeOffTopMask_topMaskKilled u) st request)
    (Reduction.MapMonad.answer_map_monad (simulateQ (topMaskKillImpl D)) (simulateQ_pure _)
      (simulateQ_bind _) _ st request)

/-- Computing a randomizer commitment avoids top mask cells. -/
theorem namedOver_commitmentAt_noTopMask (publicParam : PublicParam) (layer : Layer) (e : UInt32)
    (ρ : Digest) : NoTopMaskRead D (commitmentAt (namedOver D u) publicParam layer e ρ) :=
  noTopMaskRead_of_killed u (fun hash => commitmentAt hash publicParam layer e ρ)
    (by simp only [commitmentAt, (agreeOffTopMask_topMaskKilled u).1])
    (commitmentAt_map (simulateQ (topMaskKillImpl D)) (simulateQ_pure _) (simulateQ_bind _) _
      publicParam layer e ρ)

/-- The search of the simulator never reads the top mask cells. -/
private theorem namedOver_dealerSearch_noTopMask (st : Tsig.SignerState C) (b : Fin (2 ^ LAYER_HEIGHT))
    (tree : Tsig.BottomTree) (ρ' : Digest) :
    NoTopMaskRead D (dealerSearch (namedOver D u) st b tree ρ') :=
  noTopMaskRead_of_killed u (fun hash => dealerSearch hash st b tree ρ')
    (by simp only [dealerSearch, messageDigest, (agreeOffTopMask_topMaskKilled u).1,
      F_congr_offTopMask (agreeOffTopMask_topMaskKilled u) _ (fun h => h : ¬ IsTopMask (.randomizer _ _))])
    (dealerSearch_map (topMaskKillImpl D) _ st b tree ρ')

/-- The target from a top tree never reads the top mask cells. -/
private theorem namedOver_signatureTarget_noTopMask (top : GenTree) (st : Tsig.SignerState C)
    (b : Fin (2 ^ LAYER_HEIGHT)) (tree : Tsig.BottomTree) (x : Tsig.Point) :
    NoTopMaskRead D (signatureTarget (namedOver D u) top st b tree x) := by
  cases x with
  | randomizer layer e => exact namedOver_F_randomizer_noTopMask u _ _ _
  | chain _ _ _ _ => exact noTopMaskRead_pure _

/-- The test of a forgery never reads the top mask cells. -/
private theorem namedOver_checkForgery_noTopMask (out : Tsig.PublicOutput) (st : Tsig.SignerState C)
    (y : Tsig.Forgery × QueryLog (Tsig.OperatorSpec C)) :
    NoTopMaskRead D (Tsig.checkForgery (Tsig.scheme C (namedOver D u)) out st y) :=
  noTopMaskRead_of_killed u (fun hash => Tsig.checkForgery (Tsig.scheme C hash) out st y)
    (by simp only [Tsig.checkForgery, Tsig.scheme, (agreeOffTopMask_topMaskKilled u).1,
      honestSignature_congr_offTopMask (agreeOffTopMask_topMaskKilled u)])
    (checkForgery_map (topMaskKillImpl D) _ out st y)

/-- The parts of an operator with keys that hold no placeholder never read the top mask cells, at
each point. -/
private theorem namedOver_eval_noTopMask {keys : Tsig.Keys C} (hk : ∀ T, keys.seed T ∉ Set.range u)
    (i : C.Party) (J : C.Quorum) (x : Tsig.Point) (message : Message) :
    NoTopMaskRead D (Tsig.eval (namedOver D u) keys i J x message) := by
  unfold Tsig.eval
  exact noTopMaskRead_bind (noTopMaskRead_mapM _ _ fun T _ =>
      namedOver_prf_noTopMask u _ _ fun _ => hk T) fun _ _ =>
    noTopMaskRead_bind (noTopMaskRead_mapM _ _ fun j _ => namedOver_mask_noTopMask u _ _ _ _)
      fun _ _ => noTopMaskRead_pure _

variable (D) in
/-- The keys of the operators of the coalition hold no placeholder. -/
private def CoalitionUnplaced (dealer : Tsig.Dealer C) : Prop :=
  ∀ j ∈ D.1, ∀ T, (dealer.keys j).seed T ∉ Set.range u

private theorem namedOver_coalitionParts_noTopMask {dealer : Tsig.Dealer C} (hd : CoalitionUnplaced D u dealer)
    (J : C.Quorum) (root : Digest) (x : Tsig.Point) :
    NoTopMaskRead D (coalitionParts (namedOver D u) D (coalitionKeys D dealer) J root x) := by
  unfold coalitionParts
  refine noTopMaskRead_mapM _ _ fun j hj => ?_
  have hjD : j ∈ D.1 := by
    have := (List.mem_filter.1 hj).2
    simp only [decide_eq_true_eq] at this
    exact this.2
  simp only [coalitionKeys, hjD, ↓reduceIte]
  exact namedOver_eval_noTopMask u (hd j hjD) _ _ _ _

private theorem namedOver_topSimulatedPart_noTopMask {dealer : Tsig.Dealer C}
    (hd : CoalitionUnplaced D u dealer) (J : C.Quorum) (root : Digest) (pad : C.Party → Digest)
    (target : Digest) (i : C.Party) (x : Tsig.Point) :
    NoTopMaskRead D (topSimulatedPart (namedOver D u) D (coalitionKeys D dealer) J root pad target i x) := by
  unfold topSimulatedPart
  split
  · exact noTopMaskRead_pure _
  · split
    · exact noTopMaskRead_bind (namedOver_coalitionParts_noTopMask u hd _ _ _) fun _ _ =>
        noTopMaskRead_pure _
    · exact noTopMaskRead_pure _

/-- The part of an honest operator from the pads never reads the top mask cells when the keys of
the coalition hold no placeholder. -/
private theorem namedOver_idealTopPart_noTopMask (pads : CellPadIndex C → Digest) (top : GenTree)
    {st : Tsig.SignerState C} (hd : CoalitionUnplaced D u st.dealer) (i : C.Party) (J : C.Quorum)
    (b : Fin (2 ^ LAYER_HEIGHT)) (tree : Tsig.BottomTree) (x : Tsig.Point) :
    NoTopMaskRead D (idealTopPart (namedOver D u) D pads (signatureTarget (namedOver D u) top) st i J b
      tree x) := by
  unfold idealTopPart
  exact noTopMaskRead_bind (namedOver_signatureTarget_noTopMask u _ _ _ _ _) fun _ _ =>
    namedOver_topSimulatedPart_noTopMask u hd _ _ _ _ _ _

/-- The binding event never reads the top mask cells when the parts do not. -/
private theorem namedOver_bindingEventOver_noTopMask
    {evalPart : Tsig.Point → OracleComp (DeriveOverSpec (TopX C D)) Digest}
    (he : ∀ x, NoTopMaskRead D (evalPart x)) (publicParam : PublicParam) (J : C.Quorum)
    (i : C.Party) (top : GenTree) (b : Fin (2 ^ LAYER_HEIGHT)) (parts : C.Party → Digest) (ρ : Digest) :
    NoTopMaskRead D (bindingEventOver (namedOver D u) evalPart publicParam J i top b parts ρ) := by
  unfold bindingEventOver
  exact noTopMaskRead_bind (he _) fun _ _ =>
    noTopMaskRead_bind (namedOver_commitmentAt_noTopMask u _ _ _ _) fun _ _ => noTopMaskRead_pure _

/-- Round 2 of a top session never reads the top mask cells when the parts and the search do not. -/
private theorem namedOver_topSignRound2_noTopMask
    {evalPart : Tsig.Point → OracleComp (DeriveOverSpec (TopX C D)) Digest}
    {search : Digest → OracleComp (DeriveOverSpec (TopX C D)) (Option (Randomizer × Vector (Fin CHAIN_LENGTH) V))}
    (he : ∀ x, NoTopMaskRead D (evalPart x)) (hsearch : ∀ ρ, NoTopMaskRead D (search ρ))
    (publicParam : PublicParam) (J : C.Quorum) (i : C.Party) (top : GenTree)
    (b : Fin (2 ^ LAYER_HEIGHT)) (parts : C.Party → Digest) :
    NoTopMaskRead D (topSignRound2 (namedOver D u) evalPart search publicParam J i top b parts) := by
  unfold topSignRound2
  refine noTopMaskRead_bind (he _) fun _ _ => ?_
  dsimp only
  refine noTopMaskRead_bind (namedOver_commitmentAt_noTopMask u _ _ _ _) fun _ _ => ?_
  split
  · exact noTopMaskRead_pure _
  · refine noTopMaskRead_bind (hsearch _) fun r _ => ?_
    rcases r with _ | ⟨_, x⟩
    · exact noTopMaskRead_pure _
    · refine noTopMaskRead_bind (ofFnInOrder_isQueryBoundP_zero _ _ fun l => ?_) fun _ _ =>
        noTopMaskRead_pure _
      split
      · exact isQueryBoundP_map_of _ (he _)
      · exact isQueryBoundP_pure _ _ _

end Pieces

section Run

variable (u : {n : KeyName C // Hidden D n} → Seed)

/-- Reading or building a bottom tree preserves the dealer in every reachable state. -/
theorem bottomOnce_dealer (hash : Tsig.Hash C (OracleComp (DeriveOverSpec (TopX C D))))
    (st : Tsig.SignerState C) (b : Fin (2 ^ LAYER_HEIGHT)) :
    ∀ z ∈ support (Tsig.bottomOnce hash st b), z.2.dealer = st.dealer := by
  intro z hz
  unfold Tsig.bottomOnce at hz
  split at hz
  · rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    rfl
  · rw [mem_support_bind_iff] at hz
    obtain ⟨t, -, hz⟩ := hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    rfl

/-- **The answer of a top session never reads the top mask cells** when the keys of the coalition
hold no placeholder. -/
private theorem namedOver_topFlagAnswerOver_noTopMask (pads : CellPadIndex C → Digest) (top : GenTree)
    {st : Tsig.SignerState C} (hd : CoalitionUnplaced D u st.dealer) (request : TopRequest C) :
    NoTopMaskRead D (topFlagAnswerOver (namedOver D u) D
      (idealTopPart (namedOver D u) D pads (signatureTarget (namedOver D u) top))
      (dealerSearch (namedOver D u)) top st request) := by
  cases request with
  | round1 i J b =>
    dsimp only [topFlagAnswerOver]
    refine (noTopMaskRead_map_iff _ _).2 ?_
    dsimp only [topAnswerWith]
    split
    · exact noTopMaskRead_pure _
    · refine noTopMaskRead_bind (namedOver_bottomOnce_noTopMask u st b) fun y hy => ?_
      have hdy := bottomOnce_dealer _ st b y hy
      obtain ⟨tree, s⟩ := y
      dsimp only at hdy ⊢
      split
      · exact noTopMaskRead_pure _
      · exact noTopMaskRead_bind (namedOver_idealTopPart_noTopMask u pads top (hdy ▸ hd) _ _ _ _ _)
          fun _ _ => noTopMaskRead_pure _
  | round2 i J b parts =>
    dsimp only [topFlagAnswerOver]
    split
    · exact noTopMaskRead_pure _
    · refine noTopMaskRead_bind (namedOver_bottomOnce_noTopMask u st b) fun y hy => ?_
      have hdy := bottomOnce_dealer _ st b y hy
      obtain ⟨tree, s⟩ := y
      dsimp only at hdy ⊢
      split
      · exact noTopMaskRead_pure _
      · have he : ∀ tree x, NoTopMaskRead D (idealTopPart (namedOver D u) D pads
            (signatureTarget (namedOver D u) top) s i J b tree x) :=
          fun _ _ => namedOver_idealTopPart_noTopMask u pads top (hdy ▸ hd) _ _ _ _ _
        exact noTopMaskRead_bind (namedOver_F_randomizer_noTopMask u _ _ _) fun _ _ =>
          noTopMaskRead_bind (namedOver_bindingEventOver_noTopMask u (he _) _ _ _ _ _ _ _) fun _ _ =>
          noTopMaskRead_bind (namedOver_topSignRound2_noTopMask u (he _)
            (fun _ => namedOver_dealerSearch_noTopMask u _ _ _ _) _ _ _ _ _ _) fun _ _ =>
          noTopMaskRead_pure _

private theorem coalitionUnplaced_of_keysPlaced {w : SeedPriv C} (hu : TopPlaceholders D w u)
    {st : Tsig.SignerState C} (hst : KeysPlaced D u w st) : CoalitionUnplaced D u st.dealer := by
  intro j hj T ⟨n, hn⟩
  simp only [Tsig.Dealer.keys] at hn
  split_ifs at hn with hjT
  · rw [hst.1] at hn
    have hT : ¬ Hidden D (.term T) := fun h => h ⟨j, hj, hjT⟩
    simp only [mergePriv, hT, ↓reduceIte] at hn
    refine hu.2.1 n ?_
    rw [hn]
    exact ⟨.term T, by simp, hT, rfl⟩
  · exact hu.2.2 n hn

private theorem namedOver_staticOperators_noTopMask (request : Tsig.Request C) (st : Tsig.SignerState C) :
    NoTopMaskRead D ((staticOperators (namedOver D u) request).run st).run := by
  have hop : ∀ r, ((Tsig.operatorOracle (Tsig.scheme C (namedOver D u)) r).run st).run =
      (fun result => (result, [⟨r, result.1⟩])) <$> Tsig.answer (namedOver D u) st r := fun _ => rfl
  cases request with
  | corrupt i => exact noTopMaskRead_pure _
  | tree b => exact (hop _).symm ▸ (noTopMaskRead_map_iff _ _).2 (namedOver_answer_noTopMask u st _)
  | round1 i J leafIndex message =>
    exact (hop _).symm ▸ (noTopMaskRead_map_iff _ _).2 (namedOver_answer_noTopMask u st _)
  | round2 i J leafIndex message parts =>
    exact (hop _).symm ▸ (noTopMaskRead_map_iff _ _).2 (namedOver_answer_noTopMask u st _)

/-- **The rest of a flag run after the top tree never reads the top mask cells**, on the merged
keys of placeholders. -/
theorem namedOver_flagCallRunOver_rest_noTopMask (hn : C.n ≤ 32) {w : SeedPriv C}
    (hu : TopPlaceholders D w u) (tv : GenTree × (CellPadIndex C → Digest)) (B : TopForger HashSpec C)
    (out : Tsig.PublicOutput) (st : Tsig.SignerState C) (hst : KeysPlaced D u w st) :
    NoTopMaskRead D (flagCallRunOver (namedOver D u) D forgerOver (fun _ => pure tv)
      (fun pads top => topFlagAnswerOver (namedOver D u) D
        (idealTopPart (namedOver D u) D pads (signatureTarget (namedOver D u) top))
        (dealerSearch (namedOver D u)) top) B out st) := by
  unfold flagCallRunOver
  rw [pure_bind]
  obtain ⟨top, values⟩ := tv
  dsimp only
  refine noTopMaskRead_bind ?_ fun y _ => ?_
  · rw [StateT.run_bind, StateT.run_bind, WriterT.run_bind']
    refine noTopMaskRead_bind ?_ fun y hy => ?_
    · rw [run_lift_layers]
      exact (noTopMaskRead_map_iff _ _).2 (quiet_corruptCoalition _ D st).1
    · rw [run_lift_layers, support_map] at hy
      obtain ⟨y₀, hy₀, rfl⟩ := hy
      refine (noTopMaskRead_map_iff _ _).2 ?_
      set ans := topFlagAnswerOver (namedOver D u) D
        (idealTopPart (namedOver D u) D values (signatureTarget (namedOver D u) top))
        (dealerSearch (namedOver D u)) top with hans
      refine isQueryBoundP_run_layers (p := fun _ => False)
        (callImplOver (namedOver D u) forgerOver ans) (KeysPlaced D u w)
        (fun t f s hs z hz => ?_) (fun t ht => (ht : False).elim) (fun t _ f s hs => ?_) _ 0
        (isQueryBoundP_of_forall_not (fun _ h => h) _) _ _ ((namedOver_corruptCoalition st hst).2 y₀ hy₀)
      · rcases t with t | request | request
        · have e : (((callImplOver (namedOver D u) forgerOver ans (.inl t)).run f).run s).run =
              (fun a => (((a, (t :: f.1, f.2)), s), ∅)) <$> forgerOver (X := TopX C D) t := by
            simp [callImplOver, StateT.run_monadLift]
          rw [e, support_map] at hz
          obtain ⟨a, -, rfl⟩ := hz
          exact hs
        · rw [show (((callImplOver (namedOver D u) forgerOver ans (.inr (.inl request))).run f).run
              s).run = (((StateT.lift (staticOperators (namedOver D u) request) :
                StateT (List (unifSpec + HashSpec).Domain × Bool) (GameM _ C) _).run f).run s).run from rfl,
            run_lift_layers, support_map] at hz
          obtain ⟨p, hp, rfl⟩ := hz
          exact (namedOver_staticOperators hn request s hs).2 p hp
        · have e : (((callImplOver (namedOver D u) forgerOver ans (.inr (.inr request))).run f).run s).run =
              (fun r => (((r.1.1, (f.1, f.2 || r.1.2)), r.2), ∅)) <$> ans s request := by
            simp [callImplOver]
          rw [e, support_map] at hz
          obtain ⟨r, hr, rfl⟩ := hz
          exact (namedOver_topSessions hn values top s hs request).2 r (hans ▸ hr)
      · rcases t with (m | t) | request | request
        · have e : (((callImplOver (namedOver D u) forgerOver ans (.inl (.inl m))).run f).run s).run =
              (fun a => (((a, (.inl m :: f.1, f.2)), s), ∅)) <$> forgerOver (X := TopX C D) (.inl m) := by
            simp [callImplOver, StateT.run_monadLift]
          rw [e]
          exact (isQueryBoundP_map_iff _ _ _).2
            ((isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim)
        · have e : (((callImplOver (namedOver D u) forgerOver ans (.inl (.inr t))).run f).run s).run =
              (fun a => (((a, (.inr t :: f.1, f.2)), s), ∅)) <$> forgerOver (X := TopX C D) (.inr t) := by
            simp [callImplOver, StateT.run_monadLift]
          rw [e]
          exact (isQueryBoundP_map_iff _ _ _).2
            ((isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim)
        · rw [show (((callImplOver (namedOver D u) forgerOver ans (.inr (.inl request))).run f).run
              s).run = (((StateT.lift (staticOperators (namedOver D u) request) :
                StateT (List (unifSpec + HashSpec).Domain × Bool) (GameM _ C) _).run f).run s).run from rfl,
            run_lift_layers]
          exact (isQueryBoundP_map_iff _ _ _).2 (namedOver_staticOperators_noTopMask u request s)
        · have e : (((callImplOver (namedOver D u) forgerOver ans (.inr (.inr request))).run f).run s).run =
              (fun r => (((r.1.1, (f.1, f.2 || r.1.2)), r.2), ∅)) <$> ans s request := by
            simp [callImplOver]
          rw [e]
          rw [hans]
          exact (isQueryBoundP_map_iff _ _ _).2 (namedOver_topFlagAnswerOver_noTopMask u values top
            (coalitionUnplaced_of_keysPlaced u hu hs) request)
  · obtain ⟨⟨⟨forgery, calls, bound⟩, st'⟩, log⟩ := y
    dsimp only
    exact noTopMaskRead_bind (namedOver_checkForgery_noTopMask u out st _) fun _ _ => noTopMaskRead_pure _

end Run

end ThresholdLeanXmss.Dkg.TreeGeneration
