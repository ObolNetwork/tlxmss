module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedStart
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.DistinguisherBudget
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.ProgramFacts
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SeedLaneCouplingSigner
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedShareCommon

/-!
# The top tree at the start of the staged hop

`startTop` proves `StartTop C`, and `fixedKey` is the calculation of the staged key under fixed
answers. `topTree_fixed` gives the top tree of the dealer of `D` on the hash `keyHash` of the key
from the staged key generation.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.StagedCoupling.StartProof

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open EthLib.Cryptography.Hash.Keccak (Lanes4)
open LeanXmssStaged (PublicKeyA StateA IdealKey)
open ThresholdLeanXmss.Tprf ThresholdLeanXmss.Reduction.StagedCoupling.ShareCommon
open Tsig (Point)

variable {C : Committee}

/-! ## The key under fixed answers -/

/-- `Id.run` is the identity. A proof uses it in the place of `rfl`, which can unfold a long
vector. -/
theorem idRun {α : Type} (x : Id α) : x.run = x :=
  rfl

theorem topTree_eta (t : Tsig.TopTree) : t = ⟨t.chainEnds, t.root⟩ :=
  rfl

/-- The top tree of the dealer of `D` over a fixed hash whose derivations are those of the key. -/
theorem topTree_fixed (h : Tsig.Hash C Id) (key : IdealKey) (pk : PublicKeyA) (initial : StateA)
    (hkey : LeanXmssStaged.keyGenFromIdeal h.lanes key = (pk, initial))
    (hprf : Tsig.dealerPrf h (dealerOf pk) = key.prf h.lanes) :
    (Tsig.topTree h pk.publicKey.publicParam (valueSeeds C)).run = ⟨pk.topChainEnds, pk.publicKey.root⟩ := by
  have hfst := Tsig.keyGenFrom_fst (hash := h) (dealer := dealerOf (C := C) pk) ⟨0, 0, 0, 0⟩
  rw [hprf] at hfst
  obtain ⟨xpk, xsk, hX, rfl, -⟩ := keyGen_fields hkey
  rw [hX] at hfst
  have hchain : ∀ b : Fin (2 ^ LAYER_HEIGHT),
      Tsig.chainEnds h xpk.publicParam (valueSeeds C) .top (UInt32.ofNat b.val) =
        LeanXmssStaged.chainEnds h.lanes xpk.publicParam (key.prf h.lanes) .top (UInt32.ofNat b.val) := fun b => by
    rw [← hprf]
    rfl
  have hends : (Tsig.topTree h xpk.publicParam (valueSeeds C)).run.chainEnds =
      HashSig.ofFnInOrder (2 ^ LAYER_HEIGHT) fun b =>
        LeanXmssStaged.chainEnds h.lanes xpk.publicParam (key.prf h.lanes) .top (UInt32.ofNat b.val) := by
    simp only [Tsig.topTree, hchain]
    generalize HashSig.ofFnInOrder (2 ^ LAYER_HEIGHT) (fun b : Fin (2 ^ LAYER_HEIGHT) =>
      LeanXmssStaged.chainEnds h.lanes xpk.publicParam (key.prf h.lanes) .top (UInt32.ofNat b.val)) = E
    rfl
  have hroot : xpk.root = (Tsig.topTree h xpk.publicParam (valueSeeds C)).run.root := congrArg PublicKey.root hfst
  dsimp only
  exact (topTree_eta (Tsig.topTree h xpk.publicParam (valueSeeds C)).run).trans
    (congrArg₂ Tsig.TopTree.mk hends hroot.symm)

/-- `f` from the key at a randomizer point and at a chain start. Each other point gives zero. -/
def keyValue (key : IdealKey) : Point → Digest
  | .randomizer layer e => key.seed layer e
  | .chain layer e i mu => if mu.val = 0 then keyStart key layer e i else ⟨0, 0⟩

/-- The hash of the key under the answers, with the seeds of `D`. -/
def keyHash (answers : Answers) (key : IdealKey) : Tsig.Hash C Id where
  lanes x := evalWithAnswerFn answers (Unforgeability.H x)
  prf seed x := if seed = ⟨1, 0, 0, 0⟩ then keyValue key x else ⟨0, 0⟩
  mask _ _ _ _ := ⟨0, 0⟩

/-- The derivations of the dealer on `keyHash` are those of the key. -/
theorem dealerPrf_keyHash (answers : Answers) (key : IdealKey) (dealer : Tsig.Dealer C)
    (hpp : dealer.publicParam = key.publicParam) (hseeds : dealer.seeds = valueSeeds C) :
    Tsig.dealerPrf (keyHash answers key) dealer = key.prf (keyHash (C := C) answers key).lanes := by
  have hF : ∀ x, Tsig.F (keyHash (C := C) answers key) (valueSeeds C) x = keyValue key x :=
    F_valueSeeds _ _ (fun _ _ => rfl)
  funext publicParam a suffix
  cases a <;> simp [Tsig.dealerPrf, Tsig.thresholdPrf, LeanXmssStaged.IdealKey.prf, hseeds, hF, keyValue, keyStart, hpp,
    halfOf]
  case prf layer e j =>
    have hj : (2 * j.val + 1) / 2 = j.val := by omega
    simp only [hj]
    rfl
  case rnd => rfl

/-- `HashSig.ofFnInOrder` in the identity monad is `Vector.ofFn`. -/
theorem ofFnInOrder_id {α : Type} (n : ℕ) (f : Fin n → Id α) :
    (HashSig.ofFnInOrder n f : Vector α n) = Vector.ofFn fun i => (f i).run :=
  HashSig.ofFnInOrder_run n f

/-- The staged key under fixed answers gives `P`, the commitments, and a single-signer key related
to the dealer of `D`. This holds for each fixed hash with the lanes of the answers and the
derivations of the key. -/
theorem fixedKey : ∀ (a : Answers) (k : IdealKey) (pk : PublicKeyA) (i : StateA),
    KeygenUnder a k pk i →
    pk.publicKey.publicParam = k.publicParam ∧
    (∀ e : LeafIndex, pk.commitments[e.toNat]? =
      some (evalWithAnswerFn a (LeanXmssStaged.commitment Unforgeability.H k.publicParam e (k.seed .bottom e)))) ∧
    ∀ h : Tsig.Hash C Id,
      (∀ x, h.lanes x = evalWithAnswerFn a (Unforgeability.H x)) →
      Tsig.dealerPrf h (dealerOf pk) = k.prf h.lanes →
      Tsig.RelatedKey h (dealerOf pk) (ReplayFacts.coldKey i.secretKey) := by
  intro a k pk i hk
  have hid := keygenUnder_id hk
  obtain ⟨xpk, xsk, hX, hpk, hi⟩ := keyGen_fields hid
  have hpp : xpk.publicParam = k.publicParam := by
    have h := keygen_publicParam hk
    rw [hpk] at h
    exact h
  refine ⟨keygen_publicParam hk, fun e => ?_, fun h hlanes hprf => ?_⟩
  · rw [hpk]
    dsimp only
    rw [ofFnInOrder_id, Vector.getElem?_ofFn]
    simp only [e.toNat_lt, dite_true, UInt32.ofNat_toNat, hpp, LeanXmssStaged.commitment, idRun, evalWithAnswerFn_bind,
      evalWithAnswerFn_pure]
    rfl
  · have hH : h.lanes = fun x => (evalWithAnswerFn a (Unforgeability.H x) : Id Lanes4) := funext hlanes
    have htop : (dealerOf (C := C) pk).top = (Tsig.topTree h (dealerOf (C := C) pk).publicParam
        (dealerOf (C := C) pk).seeds).run := by
      dsimp only [dealerOf]
      exact (topTree_fixed h k pk i (hH ▸ hid) hprf).symm
    have hsk : i.secretKey = (Internal.keyGenFrom h.lanes (Tsig.dealerPrf h (dealerOf pk)) ⟨0, 0, 0, 0⟩).run.2 := by
      rw [hprf, hH, idRun, hX, hi]
    have hcold : ReplayFacts.coldKey i.secretKey = i.secretKey := by
      rw [hsk]
      rfl
    rw [hcold, hsk]
    exact Tsig.relatedKey_keyGenFrom h (dealerOf pk) htop _

/-! ## The left side: a top tree with no tagged call

The top tree reads `f` only at chain starts and asks no tagged input. So each step has one result
and keeps the state. -/

/-- The state of the ideal experiment on the left side. -/
abbrev LeftState (C : Committee) := Log C × DeferredState × SimulatorState C

/-- The monad of a run on the left side under the answers, with the record of the hash. -/
abbrev LeftM (C : Committee) := StateT (LeftState C) (StateT HashSpec.QueryCache ProbComp)

/-- `idealImpl` with each hash call sent to the oracle, also a tagged one. -/
def forwardImpl : QueryImpl (DistinguisherSpec C) (StateT (LeftState C) RomComp)
  | .inl (.inr input) => StateT.mk fun st =>
      (fun u => (u, st)) <$> (liftM ((unifSpec + HashSpec).query (.inr input)) : RomComp _)
  | t => idealImpl t

theorem forwardImpl_eq (t : (DistinguisherSpec C).Domain) (ht : ¬IsDistinguisherHash C t) :
    forwardImpl t = idealImpl t := by
  rcases t with (n | input) | request
  · rfl
  · have hx : ¬Tagged input := ht
    show _ = StateT.mk fun st => idealStepOver deferredSource st (.inl (.inr input))
    simp only [idealStepOver, hx, ite_false]
    rfl
  · rfl

/-- Two implementations that agree off `p` give one run of a computation with no query in `p`. -/
theorem simulateQ_eq_of_bound {ι : Type} {spec : OracleSpec ι} {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl impl' : QueryImpl spec m) (p : ι → Prop) [DecidablePred p] (hagree : ∀ t, ¬p t → impl t = impl' t)
    {α : Type} (oa : OracleComp spec α) (h : IsQueryBoundP oa p 0) : simulateQ impl oa = simulateQ impl' oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    have ht : ¬p t := by simpa using h.1
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      hagree t ht]
    exact bind_congr fun u => ih u (by simpa [ht] using h.2 u)

section Left

variable (answers : Answers)

/-- A computation of `D` on the left side under the answers. It keeps `pure` and `bind`. -/
def leftMap {α : Type} (oa : OracleComp (DistinguisherSpec C) α) : LeftM C α :=
  StateT.mk fun st => StateT.mk fun cache => answersRun answers ((simulateQ forwardImpl oa).run st) cache

theorem leftMap_pure {α : Type} (a : α) : leftMap (C := C) answers (pure a) = pure a :=
  StateT.ext fun st => StateT.ext fun cache => by simp [leftMap, answersRun]

theorem leftMap_bind {α β : Type} (x : OracleComp (DistinguisherSpec C) α)
    (f : α → OracleComp (DistinguisherSpec C) β) :
    leftMap answers (x >>= f) = leftMap answers x >>= fun a => leftMap answers (f a) :=
  StateT.ext fun st => StateT.ext fun cache => by simp [leftMap, answersRun]

/-- A step on the left side that gives `a` and keeps the state `st`, from each agreeing record. -/
def Good (st : LeftState C) {α : Type} (m : LeftM C α) (a : α) : Prop :=
  ∀ cache : HashSpec.QueryCache, cache.AgreesWithFn answers →
    ∀ z ∈ support ((m.run st).run cache), z.1 = (a, st) ∧ z.2.AgreesWithFn answers

theorem good_pure (st : LeftState C) {α : Type} (a : α) : Good answers st (pure a : LeftM C α) a := by
  intro cache hcache z hz
  simp only [StateT.run_pure, mem_support_pure_iff] at hz
  subst hz
  exact ⟨rfl, hcache⟩

theorem good_bind {st : LeftState C} {α β : Type} {m : LeftM C α} {a : α} {g : α → LeftM C β} {b : β}
    (hm : Good answers st m a) (hg : Good answers st (g a) b) : Good answers st (m >>= g) b := by
  intro cache hcache z hz
  simp only [StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  obtain ⟨h1, h2⟩ := hm cache hcache y hy
  rw [h1] at hz
  exact hg y.2 h2 z hz

/-- A step on the left side with its one result, with the left run and the value in the identity
monad. -/
def GoodM (st : LeftState C) (α : Type) : Type :=
  {p : LeftM C α × α // Good answers st p.1 p.2}

instance (st : LeftState C) : Monad (GoodM answers st) where
  pure a := ⟨(pure a, a), good_pure answers st a⟩
  bind x f := ⟨(x.1.1 >>= fun b => (f b).1.1, (f x.1.2).1.2), good_bind answers x.2 (f x.1.2).2⟩

/-- A point where `f` is read from the key alone. -/
def keyPoint : Point → Bool
  | .randomizer _ _ => true
  | .chain _ _ _ mu => decide (mu.val = 0)

theorem keyValue_of_not_keyPoint (key : IdealKey) {x : Point} (hx : keyPoint x = false) : keyValue key x = ⟨0, 0⟩ := by
  rcases x with ⟨layer, e, i, mu⟩ | ⟨layer, e⟩
  · have : mu.val ≠ 0 := by simpa [keyPoint] using hx
    simp [keyValue, this]
  · simp [keyPoint] at hx

/-- The read of `f` at a key point. -/
theorem deferredRead_key {x : Point} (hx : keyPoint x = true) (t : DeferredState) :
    (deferredRead x).run t = pure (keyValue t.key x, t) := by
  rcases x with ⟨layer, e, i, mu⟩ | ⟨layer, e⟩
  · have hmu : mu.val = 0 := by simpa [keyPoint] using hx
    cases layer <;> simp [deferredRead, rowRead, keyValue, hmu]
  · simp [deferredRead, rowRead, keyValue]

/-- The hash of `D` with `f` read only at the key points. -/
def cutHash (C : Committee) : Tsig.Hash C (OracleComp (DistinguisherSpec C)) where
  lanes := (hashD C).lanes
  prf seed x := if seed = ⟨1, 0, 0, 0⟩ then (if keyPoint x then askB (.value x) else pure ⟨0, 0⟩) else pure ⟨0, 0⟩
  mask := (hashD C).mask

theorem good_value (st : LeftState C) {x : Point} (hx : keyPoint x = true) :
    Good answers st (leftMap answers (askB (C := C) (.value x))) (keyValue st.2.1.key x) := by
  intro cache hcache z hz
  have hrun : (simulateQ forwardImpl (askB (C := C) (.value x))).run st = pure (keyValue st.2.1.key x, st) := by
    simp only [askB, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
    change idealStepOver deferredSource st (.inr (.value x)) = _
    simp only [idealStepOver]
    change (deferredRead x).run st.2.1 >>= (fun p => pure (p.1, st.1, p.2, st.2.2)) = _
    rw [deferredRead_key hx, pure_bind]
  simp only [leftMap, StateT.run_mk, hrun, answersRun] at hz
  subst hz
  exact ⟨rfl, hcache⟩

theorem evalWithAnswerFn_H (x : Array UInt64) :
    evalWithAnswerFn answers (Unforgeability.H x) =
      HashSig.ofOutputLanes (Id.run (answers (Hash.Keccak.lanesBytes x))) := by
  simp [HashSig.queryLanes, HashSig.oracleHash, evalWithAnswerFn]
  rfl

theorem hashD_lanes (x : Array UInt64) :
    (hashD C).lanes x = HashSig.ofOutputLanes <$>
      (liftM ((DistinguisherSpec C).query (.inl (.inr (Hash.Keccak.lanesBytes x)))) :
        OracleComp (DistinguisherSpec C) _) := by
  simp only [hashD, lanesRom, HashSig.queryLanes, HashSig.oracleHash, _root_.liftM_map]
  rfl

theorem good_lanes (st : LeftState C) (key : IdealKey) (x : Array UInt64) :
    Good answers st (leftMap answers ((hashD C).lanes x)) ((keyHash (C := C) answers key).lanes x) := by
  intro cache hcache z hz
  obtain ⟨next, hrun, hnext, -, -⟩ := answersImpl_hash_run answers (Hash.Keccak.lanesBytes x) cache hcache
  have hleft : (simulateQ forwardImpl ((hashD C).lanes x)).run st = (fun u => (HashSig.ofOutputLanes u, st)) <$>
      (liftM ((unifSpec + HashSpec).query (.inr (Hash.Keccak.lanesBytes x))) : RomComp _) := by
    rw [hashD_lanes]
    simp only [simulateQ_map, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run_map]
    rfl
  simp only [leftMap, StateT.run_mk, answersRun, hleft, simulateQ_map, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map, StateT.run_map, hrun, map_pure, mem_support_pure_iff] at hz
  subst hz
  exact ⟨congrArg (·, st) (evalWithAnswerFn_H answers x).symm, hnext⟩

theorem good_zero (st : LeftState C) :
    Good answers st (leftMap answers (pure ⟨0, 0⟩ : OracleComp (DistinguisherSpec C) Digest)) ⟨0, 0⟩ := by
  rw [leftMap_pure]
  exact good_pure answers st _

theorem good_prf (st : LeftState C) (seed : Seed) (x : Point) :
    Good answers st (leftMap answers ((cutHash C).prf seed x)) ((keyHash (C := C) answers st.2.1.key).prf seed x) := by
  by_cases hseed : seed = ⟨1, 0, 0, 0⟩
  · cases hx : keyPoint x
    · simp only [cutHash, keyHash, hseed, hx, ite_true, keyValue_of_not_keyPoint _ hx]
      exact good_zero answers st
    · simp only [cutHash, keyHash, hseed, hx, ite_true]
      exact good_value answers st hx
  · simp only [cutHash, keyHash, hseed, ite_false]
    exact good_zero answers st

/-- The hash of the left side at the state `st`, with the hash of the key as its value. -/
def goodHash (st : LeftState C) : Tsig.Hash C (GoodM answers st) where
  lanes x := ⟨(leftMap answers ((cutHash C).lanes x), (keyHash (C := C) answers st.2.1.key).lanes x),
    good_lanes answers st st.2.1.key x⟩
  prf seed x := ⟨(leftMap answers ((cutHash C).prf seed x), (keyHash (C := C) answers st.2.1.key).prf seed x),
    good_prf answers st seed x⟩
  mask _ _ _ _ := ⟨(leftMap answers (pure ⟨0, 0⟩), ⟨0, 0⟩), good_zero answers st⟩

theorem mapHash_fst (st : LeftState C) :
    MapMonad.mapHash (fun x => x.1.1) (goodHash answers st) = MapMonad.mapHash (leftMap answers) (cutHash C) :=
  rfl

theorem mapHash_snd (st : LeftState C) :
    MapMonad.mapHash (m' := Id) (fun x => x.1.2) (goodHash answers st) = keyHash (C := C) answers st.2.1.key :=
  rfl

theorem leftMap_run {α : Type} (oa : OracleComp (DistinguisherSpec C) α) (st : LeftState C)
    (cache : HashSpec.QueryCache) :
    ((leftMap answers oa).run st).run cache = answersRun answers ((simulateQ forwardImpl oa).run st) cache :=
  rfl

theorem topTree_goodHash_fst (st : LeftState C) (publicParam : PublicParam) (seeds : C.Term → Seed) :
    (Tsig.topTree (goodHash answers st) publicParam seeds).1.1 =
      leftMap answers (Tsig.topTree (cutHash C) publicParam seeds) := by
  rw [MapMonad.topTree_map_monad (leftMap answers) (leftMap_pure answers) (leftMap_bind answers), ← mapHash_fst]
  exact MapMonad.topTree_map_monad (m := GoodM answers st) (fun {β} (x : GoodM answers st β) => x.1.1)
    (fun _ => rfl) (fun _ _ => rfl) _ _ _

theorem topTree_goodHash_snd (st : LeftState C) (publicParam : PublicParam) (seeds : C.Term → Seed) :
    (Tsig.topTree (goodHash answers st) publicParam seeds).1.2 =
      Tsig.topTree (keyHash answers st.2.1.key) publicParam seeds := by
  rw [← mapHash_snd]
  exact MapMonad.topTree_map_monad (m := GoodM answers st) (m' := Id) (fun {β} (x : GoodM answers st β) => x.1.2)
    (fun _ => rfl) (fun _ _ => rfl) _ _ _

end Left

/-! ## The top tree of `D` reads `f` only at chain starts -/

/-- Chain ends of a top key read `F` only at the starts of their chains. -/
theorem chainEnds_top_congr {m : Type → Type} [Monad m] {h₁ h₂ : Tsig.Hash C m} (hl : h₁.lanes = h₂.lanes)
    {s₁ s₂ : C.Term → Seed}
    (hF : ∀ e i, Tsig.F h₁ s₁ (.chain .top e i ⟨0, by decide⟩) = Tsig.F h₂ s₂ (.chain .top e i ⟨0, by decide⟩))
    (publicParam : PublicParam) (e : UInt32) :
    Tsig.chainEnds h₁ publicParam s₁ .top e = Tsig.chainEnds h₂ publicParam s₂ .top e := by
  simp only [Tsig.chainEnds, chainStarts, Tsig.thresholdPrf, hF, hl]

theorem topTree_cut (publicParam : PublicParam) :
    Tsig.topTree (hashD C) publicParam (valueSeeds C) = Tsig.topTree (cutHash C) publicParam (valueSeeds C) := by
  have hF : ∀ e i, Tsig.F (hashD C) (valueSeeds C) (.chain .top e i ⟨0, by decide⟩) =
      Tsig.F (cutHash C) (valueSeeds C) (.chain .top e i ⟨0, by decide⟩) := fun e i => by
    rw [F_hashD, F_valueSeeds (cutHash C) (fun x => if keyPoint x then askB (.value x) else pure ⟨0, 0⟩)
      (fun _ _ => rfl)]
    rfl
  simp only [Tsig.topTree, chainEnds_top_congr (h₁ := hashD C) (h₂ := cutHash C) rfl hF,
    RealIdentity.treeRoot_congr (h₁ := hashD C) (h₂ := cutHash C) rfl]

/-- The visible top tree. -/
theorem startTop : StartTop C := by
  intro answers key pk initial rest sim cache hcache hk
  obtain ⟨hpp, -, -⟩ := fixedKey (C := C) answers key pk initial hk
  refine ⟨hpp, fun z hz => ?_⟩
  have hbound := DistinguisherBudget.topTree_zero _ DistinguisherBudget.lanes_zero DistinguisherBudget.prf_zero
    key.publicParam (valueSeeds C)
  rw [← simulateQ_eq_of_bound forwardImpl idealImpl (IsDistinguisherHash C) forwardImpl_eq _ hbound, topTree_cut,
    ← leftMap_run] at hz
  have hG := (Tsig.topTree (goodHash answers (Log.empty, ⟨key, fun _ => none, rest⟩, sim)) key.publicParam
    (valueSeeds C)).2
  rw [topTree_goodHash_fst, topTree_goodHash_snd] at hG
  obtain ⟨hz1, -⟩ := hG cache hcache z hz
  have htop := topTree_fixed (keyHash (C := C) answers key) key pk initial (keygenUnder_id hk)
    (dealerPrf_keyHash answers key (dealerOf pk) hpp rfl)
  rw [hpp] at htop
  dsimp only at hz1
  rw [hz1]
  exact ⟨htop, rfl⟩

end ThresholdLeanXmss.Reduction.StagedCoupling.StartProof
