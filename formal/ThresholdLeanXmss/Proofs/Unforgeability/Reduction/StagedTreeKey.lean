module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedTreeLeft
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedTreeRight
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.Canonical
public import ThresholdLeanXmss.Proofs.Bytes.TreeRefinement

/-!
# The tree of the staged hop, the fixed hash

Under the fixed oracle of a slice, the build of `D` is the build over a fixed hash `keyHash`. Its
lanes are the answers, and its PRF is `rowRead` of the shared key, so it is the hash of the
fixed-key calculation. `bottomTree_run` of the byte refinement then gives the tree of the staged
signer (`keyTree`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.StagedTreeProof

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open LeanXmssStaged (RequestA AnswerA PublicKeyA TreeData IdealKey StateA)
open ThresholdLeanXmss.Tprf ThresholdLeanXmss.Reduction.StagedRun ThresholdLeanXmss.Reduction.StagedCoupling
open ThresholdLeanXmss.Reduction.StagedCoupling.RunCommon
open Tsig (Point BottomTree)

variable {C : Committee}

attribute [local irreducible] LAYER_HEIGHT

/-- The hash of the build under the fixed oracle of a slice. -/
def keyHash (answers : Answers) (g : PadSlice) (table : DeferredState) : Tsig.Hash C Id :=
  MapMonad.mapHash (fun {β} (x : OracleComp (DistinguisherSpec C) β) => (simulateQ (keyImpl answers g table) x : Id β))
    (hashD C)

/-- A hash computation under the fixed oracle is its value under the answers. -/
theorem keyImpl_hash (answers : Answers) (g : PadSlice) (table : DeferredState) {α : Type} (oa : OracleComp HashSpec α) :
    simulateQ (keyImpl (C := C) answers g table) (liftM (liftM oa : OracleComp (unifSpec + HashSpec) α)) =
      evalWithAnswerFn answers oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind x k ih =>
    rw [evalWithAnswerFn_bind, DeterministicSigning.eval_liftM_query, ← ih]
    simp only [liftM_bind, simulateQ_bind]
    erw [simulateQ_spec_query]
    rfl

theorem keyHash_lanes (answers : Answers) (g : PadSlice) (table : DeferredState) (x : Array UInt64) :
    (keyHash (C := C) answers g table).lanes x = evalWithAnswerFn answers (Unforgeability.H x) := by
  simp only [keyHash, MapMonad.mapHash, hashD, lanesRom]
  exact keyImpl_hash answers g table _

theorem keyHash_F (answers : Answers) (g : PadSlice) (table : DeferredState) (x : Point) :
    (Tsig.F (keyHash (C := C) answers g table) (valueSeeds C) x).run =
      simulateQ (answersId answers) (rowRead ⟨table.key, padRows g, table.rest⟩ x) := by
  rw [keyHash, ← MapMonad.F_map_monad _ (fun _ => rfl) (fun x f => simulateQ_bind _ x f), F_hashD]
  rfl

/-- The PRF of the fixed hash is the PRF of the shared key. -/
theorem keyHash_prf (answers : Answers) (g : PadSlice) (table : DeferredState) (pk : PublicKeyA)
    (hP : pk.publicKey.publicParam = table.key.publicParam) :
    Tsig.dealerPrf (keyHash answers g table) (dealerOf (C := C) pk) =
      table.key.prf (keyHash (C := C) answers g table).lanes := by
  funext publicParam a suffix
  cases a with
  | prf layer e j =>
    simp only [Tsig.dealerPrf, Tsig.thresholdPrf, IdealKey.prf]
    change pure (⟨(Tsig.F (keyHash answers g table) (valueSeeds C) _).run.lo,
      (Tsig.F (keyHash answers g table) (valueSeeds C) _).run.hi,
      (Tsig.F (keyHash answers g table) (valueSeeds C) _).run.lo,
      (Tsig.F (keyHash answers g table) (valueSeeds C) _).run.hi⟩ : Hash.Keccak.Lanes4) = _
    have h₀ : (2 * j.val) / 2 = j.val := by omega
    have h₁ : (2 * j.val + 1) / 2 = j.val := by omega
    simp only [keyHash_F, rowRead, keyStart, halfOf, ite_true, simulateQ_pure, Nat.mul_mod_right, h₀, h₁,
      Nat.add_mod, Nat.zero_add, Nat.one_mod]
    rfl
  | rnd layer e =>
    simp only [Tsig.dealerPrf, Tsig.thresholdPrf, IdealKey.prf]
    change (keyHash answers g table).lanes (thInput publicParam (Address.rnd layer e)
      (Hash.Keccak.Lanes2.toArray (Tsig.F (keyHash answers g table) (valueSeeds C) _).run ++ suffix)) = _
    rw [keyHash_F]
    rfl
  | param => simp [Tsig.dealerPrf, IdealKey.prf, dealerOf, hP]
  | _ => rfl

/-- With the kept trees replayed, a fetch under the answers gives the build of its tree. -/
theorem fetch_eval {answers : Answers} {c : Cache} (hc : c.AgreesWithFn answers) {key : IdealKey} {sk : SecretKey}
    (hkept : LeanXmssStaged.CappedChain.KeptResolve c key sk) (b : ℕ) :
    (evalWithAnswerFn answers (Internal.fetchTreeWith Unforgeability.H (key.prf Unforgeability.H) sk b)).1 =
      evalWithAnswerFn answers (Internal.cacheTreeWith Unforgeability.H (key.prf Unforgeability.H) sk b) := by
  unfold Internal.fetchTreeWith
  split
  next t ht =>
    have hidx : t.index = b := by simpa using List.find?_some ht
    have hres := hkept t (List.mem_of_find?_eq_some ht)
    rw [hidx] at hres
    exact (hres.eval answers fun x a hx => hc hx).symm
  next => simp

/-- A chain step on the lanes of the fixed hash is the chain step of `rowRead`. -/
theorem keyHash_chainStep (answers : Answers) (g : PadSlice) (table : DeferredState) (publicParam : PublicParam)
    (e : UInt32) (i : Fin V) (mu : Fin (CHAIN_LENGTH - 1)) (y : Digest) :
    (chainStep (keyHash (C := C) answers g table).lanes publicParam .bottom e i mu y).run =
      simulateQ (answersId answers) (chainStep lanesRom publicParam .bottom e i mu y) := by
  rw [chainStep, chainStep, Xmss.th_map_monad (m' := Id) (fun {β} (x : RomComp β) => (simulateQ (answersId answers) x : Id β))
    (fun _ => rfl) (fun x f => simulateQ_bind _ x f)]
  congr 2

theorem staged_bottomKey (b k : Fin (2 ^ LAYER_HEIGHT)) : LeanXmssStaged.bottomKey b k = Tsig.bottomKey b k := rfl

theorem toNat_bottomKey (b k : Fin (2 ^ LAYER_HEIGHT)) :
    (Tsig.bottomKey b k).toNat = 2 ^ LAYER_HEIGHT * b.val + k.val := by
  have hb := b.isLt
  have hk := k.isLt
  have hsize : 2 ^ LAYER_HEIGHT * b.val + k.val < UInt32.size := by
    simp only [LAYER_HEIGHT, UInt32.size] at *
    omega
  simp only [Tsig.bottomKey, UInt32.toNat_ofNat_of_lt' hsize]

theorem padRows_bottomKey (g : PadSlice) (b k : Fin (2 ^ LAYER_HEIGHT)) (i : Fin V) (β : Bool) :
    padRows g ((Tsig.bottomKey b k).toFin, i, β) = g (k, i, β) := by
  have hk := k.isLt
  have h : (Tsig.bottomKey b k).toFin.val % 2 ^ LAYER_HEIGHT = k.val := by
    rw [UInt32.toFin_val, toNat_bottomKey]
    simp only [LAYER_HEIGHT] at *
    omega
  simp only [padRows, h]

/-- The masked entries of a row of the build are the pads of the slice. -/
theorem keyHash_chainRow (answers : Answers) (g : PadSlice) (table : DeferredState) (b k : Fin (2 ^ LAYER_HEIGHT))
    (i : Fin V) :
    ((Tsig.chainRow (keyHash (C := C) answers g table) table.key.publicParam (valueSeeds C) (Tsig.bottomKey b k) i).run).1 =
        Tsig.lanes2 (g (k, i, false)) ∧
      ((Tsig.chainRow (keyHash (C := C) answers g table) table.key.publicParam (valueSeeds C) (Tsig.bottomKey b k) i).run).2.1 =
        Tsig.lanes2 (g (k, i, true)) := by
  simp only [Tsig.chainRow, Id.run_bind, keyHash_F, keyHash_chainStep]
  simp only [rowRead, padRows_bottomKey]
  exact ⟨xor_xor_cancel _ _, xor_xor_cancel _ _⟩

theorem keyHash_chainEnds (answers : Answers) (g : PadSlice) (table : DeferredState) (pk : PublicKeyA)
    (hP : pk.publicKey.publicParam = table.key.publicParam) (layer : Layer) (e : UInt32) :
    (Tsig.chainEnds (keyHash (C := C) answers g table) pk.publicKey.publicParam (valueSeeds C) layer e).run =
      evalWithAnswerFn answers (LeanXmssStaged.chainEnds Unforgeability.H table.key.publicParam (table.key.prf Unforgeability.H)
        layer e) := by
  have h : Tsig.chainEnds (keyHash (C := C) answers g table) pk.publicKey.publicParam (valueSeeds C) layer e =
      LeanXmssStaged.chainEnds (keyHash (C := C) answers g table).lanes pk.publicKey.publicParam
        (Tsig.dealerPrf (keyHash answers g table) (dealerOf (C := C) pk)) layer e := rfl
  have hH : (fun x => evalWithAnswerFn answers (Unforgeability.H x)) = (keyHash (C := C) answers g table).lanes :=
    funext fun x => (keyHash_lanes answers g table x).symm
  rw [h, keyHash_prf answers g table pk hP, hP, LeanXmssStaged.chainEnds_map_monad (m' := Id)
    (fun {β} (x : OracleComp HashSpec β) => (evalWithAnswerFn answers x : Id β)) (fun _ => rfl)
    (fun x f => evalWithAnswerFn_bind answers x f), hH]
  rfl

theorem keyHash_commitment (answers : Answers) (g : PadSlice) (table : DeferredState) (e : UInt32) :
    (Tsig.commitment (keyHash (C := C) answers g table) table.key.publicParam e
        (Tsig.F (keyHash (C := C) answers g table) (valueSeeds C) (.randomizer .bottom e)).run).run =
      evalWithAnswerFn answers (LeanXmssStaged.commitment Unforgeability.H table.key.publicParam e (table.key.seed .bottom e)) := by
  rw [keyHash_F, commitment_eq]
  simp only [LeanXmssStaged.commitment, evalWithAnswerFn_bind, evalWithAnswerFn_pure, keyHash_lanes]
  rfl

/-- The tree of `treeR` without its top seed, from a reply of the staged signer and the pads. -/
def replyTree (pk : PublicKeyA) (b : Fin (2 ^ LAYER_HEIGHT)) (g : PadSlice) : Option AnswerA → Option BottomTree
  | some (.tree data) => some (treeAnswer pk b data g).1
  | _ => none

/-- The last entry of a row is the end of its chain. -/
theorem chainRow_end (h : Tsig.Hash C Id) (dealer : Tsig.Dealer C) (b k : Fin (2 ^ LAYER_HEIGHT)) (i : Fin V) :
    (Tsig.chainRow h dealer.publicParam dealer.seeds (Tsig.bottomKey b k) i).run.2.2 =
      (Tsig.chainEnds h dealer.publicParam dealer.seeds .bottom (Tsig.bottomKey b k)).run[i] := by
  have hb := b.isLt
  have hk := k.isLt
  have hn : (2 ^ LAYER_HEIGHT * b.val + k.val) / 2 ^ LAYER_HEIGHT = b.val := by
    simp only [LAYER_HEIGHT] at *
    omega
  have hm : (2 ^ LAYER_HEIGHT * b.val + k.val) % 2 ^ LAYER_HEIGHT = k.val := by
    simp only [LAYER_HEIGHT] at *
    omega
  have hends := Tsig.ends_bottomTree h dealer b ⟨Vector.ofFn fun k => Vector.ofFn fun i =>
    (Tsig.chainRow h dealer.publicParam dealer.seeds (Tsig.bottomKey b k) i).run, Vector.replicate _ ⟨0, 0⟩, ⟨0, 0⟩,
      ⟨⟨0, 0⟩, Vector.replicate V ⟨0, 0⟩, Vector.replicate LAYER_HEIGHT ⟨0, 0⟩⟩⟩ rfl hn
  rw [show UInt32.ofNat (2 ^ LAYER_HEIGHT * b.val + k.val) = Tsig.bottomKey b k from rfl] at hends
  rw [← hends]
  simp [BottomTree.ends, hm]

theorem reply_error (answers : Answers) (key : IdealKey) (b : Fin (2 ^ LAYER_HEIGHT)) (T : CachedTree) (err : XmssError)
    (h : T.top = .error err) : evalWithAnswerFn answers (LeanXmssStaged.CappedChain.treeReply key b T) = none := by
  simp [LeanXmssStaged.CappedChain.treeReply, h]

theorem reply_ok (answers : Answers) (key : IdealKey) (b : Fin (2 ^ LAYER_HEIGHT)) (T : CachedTree)
    (top : LayerSignature) (h : T.top = .ok top) :
    evalWithAnswerFn answers (LeanXmssStaged.CappedChain.treeReply key b T) = some (.tree ⟨Vector.ofFn fun k =>
      evalWithAnswerFn answers (LeanXmssStaged.chainEnds Unforgeability.H key.publicParam (key.prf Unforgeability.H) .bottom
        (LeanXmssStaged.bottomKey b k)), T.tree.value, top, key.seed .top (UInt32.ofNat b.val)⟩) := by
  simp only [LeanXmssStaged.CappedChain.treeReply, h, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  rw [show (evalWithAnswerFn answers (Xmss.ofFnInOrder (2 ^ LAYER_HEIGHT) fun k => LeanXmssStaged.chainEnds Unforgeability.H
      key.publicParam (key.prf Unforgeability.H) .bottom (LeanXmssStaged.bottomKey b k)) : Id _) = _ from
    HashSig.ofFnInOrder_map_monad (n := Id) (fun {β} (x : OracleComp HashSpec β) => (evalWithAnswerFn answers x : Id β))
      (fun _ => rfl) (fun x f => evalWithAnswerFn_bind answers x f) _ _]
  congr 3
  exact HashSig.ofFnInOrder_run _ _

/-- The build under the fixed hash is the tree of the staged signer, with the pads of the slice,
also when the top signature fails. -/
theorem keyTree (answers : Answers) (pk : PublicKeyA) (b : Fin (2 ^ LAYER_HEIGHT)) (g : PadSlice)
    (table : DeferredState) (w : StagedRun.World C) (initial : StateA) (htk : table.key = w.signer.key)
    (hagree : w.cache.AgreesWithFn answers) (hfam : LeanXmssStaged.CappedChain.KeyFamily w.cache initial w.signer)
    (hP : pk.publicKey.publicParam = w.signer.key.publicParam)
    (hcomm : ∀ e : LeafIndex, pk.commitments[e.toNat]? =
      some (evalWithAnswerFn answers (LeanXmssStaged.commitment Unforgeability.H w.signer.key.publicParam e
        (w.signer.key.seed .bottom e))))
    (hrel : Tsig.RelatedKey (keyHash answers g table) (dealerOf (C := C) pk) (ReplayFacts.coldKey initial.secretKey)) :
    (Tsig.bottomTree (keyHash (C := C) answers g table) pk.publicKey.publicParam (valueSeeds C)
        ⟨pk.topChainEnds, pk.publicKey.root⟩ b).run =
      replyTree pk b g (requestValue answers w (.tree b)).1 := by
  have hP' : pk.publicKey.publicParam = table.key.publicParam := hP.trans (congrArg _ htk.symm)
  have hH : (fun x => evalWithAnswerFn answers (Unforgeability.H x)) = (keyHash (C := C) answers g table).lanes :=
    funext fun x => (keyHash_lanes answers g table x).symm
  have hreply : (requestValue answers w (.tree b)).1 = evalWithAnswerFn answers (LeanXmssStaged.CappedChain.treeReply
      w.signer.key b (evalWithAnswerFn answers (Internal.cacheTreeWith Unforgeability.H
        (w.signer.key.prf Unforgeability.H) w.signer.secretKey b.val))) := by
    unfold requestValue
    rw [LeanXmssStaged.CappedChain.answerA_tree_eq]
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    rw [fetch_eval hagree hfam.2.2.2]
  have hT : (Internal.cacheTreeWith (keyHash (C := C) answers g table).lanes
      (Tsig.dealerPrf (keyHash answers g table) (dealerOf (C := C) pk)) (ReplayFacts.coldKey initial.secretKey)
        b.val).run = evalWithAnswerFn answers (Internal.cacheTreeWith Unforgeability.H
          (w.signer.key.prf Unforgeability.H) w.signer.secretKey b.val) := by
    rw [keyHash_prf answers g table pk hP', LeanXmssStaged.CappedChain.cacheTreeWith_congr _
      (ReplayFacts.coldKey initial.secretKey) w.signer.secretKey b.val hfam.2.1 hfam.2.2.1,
      Xmss.cacheTreeWith_map_monad (m' := Id) (fun {β} (x : OracleComp HashSpec β) => (evalWithAnswerFn answers x : Id β))
        (fun _ => rfl) (fun x f => evalWithAnswerFn_bind answers x f),
      LeanXmssStaged.prf_map_monad (m' := Id) (fun {β} (x : OracleComp HashSpec β) => (evalWithAnswerFn answers x : Id β))
        (fun _ => rfl), hH, htk]
    rfl
  have hB := Tsig.bottomTree_run hrel b
  rw [hT] at hB
  rw [hreply]
  clear hreply
  generalize evalWithAnswerFn answers (Internal.cacheTreeWith Unforgeability.H
    (w.signer.key.prf Unforgeability.H) w.signer.secretKey b.val) = T at hB ⊢
  have hd : dealerOf (C := C) pk = ⟨pk.publicKey.publicParam, valueSeeds C, fun _ => ⟨0, 0, 0, 0⟩,
      ⟨pk.topChainEnds, pk.publicKey.root⟩⟩ := rfl
  rw [hd] at hB
  dsimp only at hB
  generalize hX : (Tsig.bottomTree (keyHash (C := C) answers g table) pk.publicKey.publicParam (valueSeeds C)
    ⟨pk.topChainEnds, pk.publicKey.root⟩ b).run = X at hB ⊢
  cases htop : T.top with
  | error err =>
    rw [htop] at hB
    simp only [Except.toOption, Option.map_none, Option.map_eq_none_iff] at hB
    rw [hB, reply_error answers w.signer.key b T err htop]
    rfl
  | ok top =>
    rw [htop] at hB
    simp only [Except.toOption, Option.map_some, Option.map_eq_some_iff] at hB
    obtain ⟨t, rfl, hrt⟩ := hB
    obtain ⟨hcpk, hcom⟩ := Tsig.bottomTree_some _ hX
    rw [reply_ok answers w.signer.key b T top htop]
    simp only [replyTree, treeAnswer, Option.some.injEq]
    obtain ⟨cpk, com, root, sig⟩ := t
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrt
    dsimp only at hcpk hcom
    subst hcpk hcom
    refine (BottomTree.mk.injEq _ _ _ _ _ _ _ _).mpr ⟨?_, ?_, rfl, rfl⟩
    · refine congrArg Vector.ofFn (funext fun k => congrArg Vector.ofFn (funext fun i => ?_))
      have hrow := keyHash_chainRow (C := C) answers g table b k i
      have hend := chainRow_end (keyHash (C := C) answers g table) (dealerOf pk) b k i
      rw [← hP'] at hrow
      refine Prod.ext hrow.1 (Prod.ext hrow.2 (hend.trans ?_))
      dsimp only
      simp only [Vector.getElem_ofFn, Fin.getElem_fin]
      rw [show (dealerOf (C := C) pk).publicParam = pk.publicKey.publicParam from rfl,
        show (dealerOf (C := C) pk).seeds = valueSeeds C from rfl,
        keyHash_chainEnds answers g table pk hP' .bottom (Tsig.bottomKey b k), htk]
      exact congrArg (fun e => (evalWithAnswerFn answers (LeanXmssStaged.chainEnds Unforgeability.H w.signer.key.publicParam
        (w.signer.key.prf Unforgeability.H) .bottom e))[i]) (staged_bottomKey b k).symm
    · refine congrArg Vector.ofFn (funext fun k => ?_)
      rw [hP', keyHash_commitment, htk, hcomm]
      rfl

end ThresholdLeanXmss.Reduction.StagedTreeProof
