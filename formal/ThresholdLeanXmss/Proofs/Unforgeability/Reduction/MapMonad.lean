module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.Distinguisher
public import EthLib.Cryptography.Proofs.Xmss.MapMonad

/-!
# The threshold algorithms commute with maps of monads

Take a map `φ` of monads that keeps `pure` and `bind`. It sends each algorithm of
`ThresholdLeanXmss/Sign.lean` and `ThresholdLeanXmss/Proofs/Correctness/Statement.lean` over a
hash to the algorithm over the image of the hash, `mapHash φ hash`. Each other input with an effect,
for example the answer function of the operators, is mapped too. The dealer also needs a map
that keeps the lift of coins, and the bottom tree and signing need two lawful monads. A simulation
of the oracle queries of a computation is such a map, so `SchemeMapped.lean` uses it.

The model is EthLib `Xmss/MapMonad.lean`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.MapMonad

open OracleComp
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open Tsig (Point Hash Keys Dealer SignerState OperatorSpec BottomTree TopTree)

variable {C : Committee}

/-- The hash calls over the image of a map of monads. -/
def mapHash {m m' : Type → Type} (φ : ∀ {β : Type}, m β → m' β) (hash : Hash C m) : Hash C m' where
  lanes input := φ (hash.lanes input)
  prf seed x := φ (hash.prf seed x)
  mask key x message J := φ (hash.mask key x message J)

/-- The image of the hash calls from one hash on lanes and one on bytes, under a map of lawful
monads. -/
theorem mapHash_ofBytes {m m' : Type → Type} [Monad m] [Monad m'] [LawfulMonad m] [LawfulMonad m']
    (φ : ∀ {β : Type}, m β → m' β) (map_pure : ∀ {β : Type} (b : β), φ (pure b) = pure b)
    (map_bind : ∀ {β γ : Type} (x : m β) (f : β → m γ), φ (x >>= f) = φ x >>= fun b => φ (f b))
    (lanes : Array UInt64 → m Lanes4) (bytes : ByteArray → m (Vector UInt8 32)) :
    mapHash φ (Hash.ofBytes lanes bytes : Hash C m) =
      Hash.ofBytes (fun input => φ (lanes input)) fun input => φ (bytes input) := by
  simp only [mapHash, Hash.ofBytes, HashSig.map_monad_map φ map_pure map_bind]

section Map

variable {m m' : Type → Type} [Monad m] [Monad m'] (φ : ∀ {β : Type}, m β → m' β)
  (map_pure : ∀ {β : Type} (b : β), φ (pure b) = pure b)
  (map_bind : ∀ {β γ : Type} (x : m β) (f : β → m γ), φ (x >>= f) = φ x >>= fun b => φ (f b))
  (hash : Hash C m)

include map_pure map_bind

/-! ## The threshold PRF -/

/-- A monadic map of a list, over the image of its function. -/
theorem mapM_map_monad {α β : Type} (f : α → m β) (l : List α) :
    φ (l.mapM f) = l.mapM fun a => φ (f a) := by
  unfold List.mapM
  suffices h : ∀ acc, φ (List.mapM.loop f l acc) = List.mapM.loop (fun a => φ (f a)) l acc from h []
  induction l with
  | nil => exact fun acc => map_pure _
  | cons a l ih => exact fun acc => (map_bind _ _).trans (bind_congr fun b => ih (b :: acc))

/-- `F(x)`, over the image of the hash. -/
theorem F_map_monad (seeds : C.Term → Seed) (x : Point) :
    φ (Tsig.F hash seeds x) = Tsig.F (mapHash φ hash) seeds x := by
  simp only [Tsig.F, map_bind, map_pure, mapM_map_monad φ map_pure map_bind]
  rfl

/-- `Eval'`, over the image of the hash. -/
theorem eval_map_monad (keys : Keys C) (i : C.Party) (J : C.Quorum) (x : Point) (message : Message) :
    φ (Tsig.eval hash keys i J x message) = Tsig.eval (mapHash φ hash) keys i J x message := by
  simp only [Tsig.eval, map_bind, map_pure, mapM_map_monad φ map_pure map_bind]
  rfl

/-- The derivations of PRAWNS, over the image of the hash. -/
theorem thresholdPrf_map_monad (seeds : C.Term → Seed) :
    (fun publicParam a suffix => φ (Tsig.thresholdPrf hash seeds publicParam a suffix)) =
      Tsig.thresholdPrf (mapHash φ hash) seeds := by
  funext publicParam a suffix
  cases a <;> simp only [Tsig.thresholdPrf, map_bind, map_pure, F_map_monad φ map_pure map_bind]
  rfl

/-! ## Trees -/

/-- The chain ends of a key, over the image of the hash. -/
theorem chainEnds_map_monad (publicParam : PublicParam) (seeds : C.Term → Seed) (layer : Layer) (e : UInt32) :
    φ (Tsig.chainEnds hash publicParam seeds layer e) =
      Tsig.chainEnds (mapHash φ hash) publicParam seeds layer e := by
  simp only [Tsig.chainEnds, map_bind, chainStarts_map_monad φ map_pure map_bind,
    thresholdPrf_map_monad φ map_pure map_bind, HashSig.ofFnInOrder_map_monad φ map_pure map_bind,
    chain_map_monad φ map_pure map_bind]
  rfl

/-- A node of a tree over given chain ends, over the image of the hash. -/
theorem treeRoot_map_monad (publicParam : PublicParam) (layer : Layer) (ends : ℕ → Vector Digest V) (j : ℕ) :
    φ (Tsig.treeRoot hash publicParam layer ends j) = Tsig.treeRoot (mapHash φ hash) publicParam layer ends j := by
  simp only [Tsig.treeRoot, Merkle.node_map _ φ map_bind, nodeHash, otsLeafHash, th_map_monad φ map_pure map_bind]
  rfl

/-- The path of a key in a tree over given chain ends, over the image of the hash. -/
theorem treePath_map_monad (publicParam : PublicParam) (layer : Layer) (ends : ℕ → Vector Digest V) (e : ℕ) :
    φ (Tsig.treePath hash publicParam layer ends e) = Tsig.treePath (mapHash φ hash) publicParam layer ends e := by
  simp only [Tsig.treePath, Merkle.path_map _ φ map_pure map_bind, nodeHash, otsLeafHash,
    th_map_monad φ map_pure map_bind]
  rfl

/-- The top tree, over the image of the hash. -/
theorem topTree_map_monad (publicParam : PublicParam) (seeds : C.Term → Seed) :
    φ (Tsig.topTree hash publicParam seeds) = Tsig.topTree (mapHash φ hash) publicParam seeds := by
  simp only [Tsig.topTree, map_bind, map_pure, HashSig.ofFnInOrder_map_monad φ map_pure map_bind,
    chainEnds_map_monad φ map_pure map_bind, treeRoot_map_monad φ map_pure map_bind]

/-- A row of `cpk`, over the image of the hash. -/
theorem chainRow_map_monad (publicParam : PublicParam) (seeds : C.Term → Seed) (e : UInt32) (i : Fin V) :
    φ (Tsig.chainRow hash publicParam seeds e i) = Tsig.chainRow (mapHash φ hash) publicParam seeds e i := by
  simp only [Tsig.chainRow, map_bind, map_pure, F_map_monad φ map_pure map_bind, chainStep,
    th_map_monad φ map_pure map_bind]
  rfl

/-- The commitment to a randomizer value, over the image of the hash. -/
theorem commitment_map_monad (publicParam : PublicParam) (e : UInt32) (ρ : Digest) :
    φ (Tsig.commitment hash publicParam e ρ) = Tsig.commitment (mapHash φ hash) publicParam e ρ := by
  simp only [Tsig.commitment, map_bind, map_pure]
  rfl

/-- Building the optional bottom tree commutes with the map. The proof needs the two lawful
monads. -/
theorem bottomTree_map_monad [LawfulMonad m] [LawfulMonad m'] (publicParam : PublicParam)
    (seeds : C.Term → Seed) (top : TopTree) (b : Fin (2 ^ LAYER_HEIGHT)) :
    φ (Tsig.bottomTree hash publicParam seeds top b) =
      Tsig.bottomTree (mapHash φ hash) publicParam seeds top b := by
  simp only [Tsig.bottomTree, map_bind, HashSig.ofFnInOrder_map_monad φ map_pure map_bind,
    chainRow_map_monad φ map_pure map_bind, F_map_monad φ map_pure map_bind,
    commitment_map_monad φ map_pure map_bind, treeRoot_map_monad φ map_pure map_bind]
  refine bind_congr fun cpk => bind_congr fun commitments => bind_congr fun root => ?_
  rw [otsSign_map_monad φ map_pure map_bind, thresholdPrf_map_monad φ map_pure map_bind]
  refine bind_congr fun signed => ?_
  rcases signed with _ | ⟨randomizer, chainValues⟩
  · exact map_pure _
  · simp only [map_bind, treePath_map_monad φ map_pure map_bind, layerRoot_map_monad φ map_pure map_bind]
    refine bind_congr fun path => bind_congr fun topRoot => ?_
    split <;> exact map_pure _

/-! ## The dealer -/

/-- `KeyGen`, over the image of the hash, for a map that keeps the lift of coins. -/
theorem dealerKeyGen_map_monad [MonadLiftT ProbComp m] [MonadLiftT ProbComp m']
    (map_lift : ∀ {β : Type} (x : ProbComp β), φ (liftM x : m β) = liftM x) :
    φ (Tsig.dealerKeyGen hash : m (Dealer C)) = Tsig.dealerKeyGen (mapHash φ hash) := by
  simp only [Tsig.dealerKeyGen, map_bind, map_pure, map_lift, topTree_map_monad φ map_pure map_bind]

/-! ## Signing -/

-- From the codeword search on, both monads are lawful.
section Lawful

variable [LawfulMonad m] [LawfulMonad m']

/-- The codeword from an opened randomizer value, over the image of the hash. -/
theorem signCodeword_map_monad (publicParam : PublicParam) (c : Digest) (e : UInt32) (message : Message)
    (ρ : Digest) :
    φ (Tsig.signCodeword hash publicParam c e message ρ) =
      Tsig.signCodeword (mapHash φ hash) publicParam c e message ρ := by
  simp only [Tsig.signCodeword, map_bind, commitment_map_monad φ map_pure map_bind]
  refine bind_congr fun commitment => ?_
  split
  · exact map_pure _
  · simp only [map_bind, findCodeword_map_monad φ map_pure map_bind]
    rfl

/-- Round 2 of a signer, over the image of the hash. -/
theorem signRound2_map_monad (keys : Keys C) (i : C.Party) (J : C.Quorum) (c : Digest) (e : UInt32)
    (message : Message) (parts : C.Party → Digest) :
    φ (Tsig.signRound2 hash keys i J c e message parts) =
      Tsig.signRound2 (mapHash φ hash) keys i J c e message parts := by
  simp only [Tsig.signRound2, map_bind, signCodeword_map_monad φ map_pure map_bind]
  refine bind_congr fun found => ?_
  rcases found with _ | ⟨_, x⟩
  · exact map_pure _
  · simp only [map_bind, map_pure, HashSig.ofFnInOrder_map_monad φ map_pure map_bind]
    congr 2
    funext l
    split
    · rw [HashSig.map_monad_map φ map_pure map_bind, eval_map_monad φ map_pure map_bind]
    · exact map_pure _

/-- `signRound2With`, over the images of the hash and of the share. -/
theorem signRound2With_map_monad (share : Point → m Digest) (publicParam : PublicParam) (J : C.Quorum)
    (c : Digest) (e : UInt32) (message : Message) (parts : C.Party → Digest) :
    φ (signRound2With hash share publicParam J c e message parts) =
      signRound2With (mapHash φ hash) (fun x => φ (share x)) publicParam J c e message parts := by
  simp only [signRound2With, map_bind, signCodeword_map_monad φ map_pure map_bind]
  refine bind_congr fun found => ?_
  rcases found with _ | ⟨_, x⟩
  · exact map_pure _
  · simp only [map_bind, map_pure, HashSig.ofFnInOrder_map_monad φ map_pure map_bind]
    congr 2
    funext l
    split
    · rw [HashSig.map_monad_map φ map_pure map_bind]
    · exact map_pure _

/-- The signature of the honest quorums, over the image of the hash. -/
theorem honestSignature_map_monad (dealer : Dealer C) (leafIndex : LeafIndex) (message : Message) :
    φ (Tsig.honestSignature hash dealer leafIndex message) =
      Tsig.honestSignature (mapHash φ hash) dealer leafIndex message := by
  simp only [Tsig.honestSignature, map_bind, bottomTree_map_monad φ map_pure map_bind]
  refine bind_congr fun tree => ?_
  rcases tree with _ | tree
  · exact map_pure _
  · rw [map_bind, otsSign_map_monad φ map_pure map_bind, thresholdPrf_map_monad φ map_pure map_bind]
    refine bind_congr fun signed => ?_
    rcases signed with _ | ⟨randomizer, chainValues⟩
    · exact map_pure _
    · simp only [map_bind, map_pure, treePath_map_monad φ map_pure map_bind]

/-! ## The operators -/

/-- A bottom tree, built once, over the image of the hash. -/
theorem bottomOnce_map_monad (st : SignerState C) (b : Fin (2 ^ LAYER_HEIGHT)) :
    φ (Tsig.bottomOnce hash st b) = Tsig.bottomOnce (mapHash φ hash) st b := by
  unfold Tsig.bottomOnce
  split
  · exact map_pure _
  · simp only [map_bind, map_pure, bottomTree_map_monad φ map_pure map_bind]

/-- The operators on a query, over the image of the hash. -/
theorem answer_map_monad (st : SignerState C) (request : Tsig.Request C) :
    φ (Tsig.answer hash st request) = Tsig.answer (mapHash φ hash) st request := by
  cases request with
  | corrupt i =>
      simp only [Tsig.answer]
      split <;> exact map_pure _
  | tree b =>
      simp only [Tsig.answer, map_bind, bottomOnce_map_monad φ map_pure map_bind]
      refine bind_congr fun x => ?_
      rcases x with ⟨_ | tree, st⟩
      · exact map_pure _
      · simp only [map_bind, map_pure, F_map_monad φ map_pure map_bind]
  | round1 i J leafIndex message =>
      simp only [Tsig.answer]
      split
      · exact map_pure _
      · simp only [map_bind, map_pure, eval_map_monad φ map_pure map_bind]
  | round2 i J leafIndex message parts =>
      simp only [Tsig.answer]
      split
      · exact map_pure _
      · simp only [map_bind, bottomOnce_map_monad φ map_pure map_bind]
        refine bind_congr fun x => ?_
        rcases x with ⟨_ | tree, st⟩
        · exact map_pure _
        · simp only [map_bind, map_pure, eval_map_monad φ map_pure map_bind,
            signRound2_map_monad φ map_pure map_bind]

/-- `answerWith`, over the images of the hash, of the share and of the key handover. -/
theorem answerWith_map_monad (share : C.Party → C.Quorum → Point → Message → m Digest)
    (keys : C.Party → m (Keys C)) (st : SignerState C) (request : Tsig.Request C) :
    φ (answerWith hash share keys st request) =
      answerWith (mapHash φ hash) (fun i J x ec => φ (share i J x ec)) (fun i => φ (keys i)) st request := by
  cases request with
  | corrupt i =>
      simp only [answerWith]
      split
      · exact map_pure _
      · simp only [map_bind, map_pure]
  | tree b =>
      simp only [answerWith, map_bind, bottomOnce_map_monad φ map_pure map_bind]
      refine bind_congr fun x => ?_
      rcases x with ⟨_ | tree, st⟩
      · exact map_pure _
      · simp only [map_bind, map_pure, F_map_monad φ map_pure map_bind]
  | round1 i J leafIndex message =>
      simp only [answerWith]
      split
      · exact map_pure _
      · simp only [map_bind, map_pure]
  | round2 i J leafIndex message parts =>
      simp only [answerWith]
      split
      · exact map_pure _
      · simp only [map_bind, bottomOnce_map_monad φ map_pure map_bind]
        refine bind_congr fun x => ?_
        rcases x with ⟨_ | tree, st⟩
        · exact map_pure _
        · simp only [map_bind, map_pure, signRound2With_map_monad φ map_pure map_bind]

end Lawful

end Map

end ThresholdLeanXmss.Reduction.MapMonad
