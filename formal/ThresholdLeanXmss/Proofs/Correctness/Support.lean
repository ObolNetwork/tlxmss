module

public import ThresholdLeanXmss.Proofs.Correctness.Proof
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.MapMonad

/-!
# The support form of `SignsCorrectly`

The quorum run commutes with maps of monads, as the algorithms of
`Proofs/Unforgeability/Reduction/MapMonad.lean` do.
So after the coins of the dealer, the honest run with the hash answered by one total table is the
run of `SignsCorrectly` with the hash of that table.
With `exists_agreesWithFn_mem_support_simulateQ_unifFwdAnswerImpl_iff` of VCVio, an honest run in
the random-oracle model from each cache gives no `some false`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Tsig

open OracleComp OracleSpec
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec queryLanes)
open EthLib.Cryptography.Hash.Keccak (digestEquiv)
open EthLib.Cryptography.SufCma (runIn)
open EthLib.Base (listEquivByteArray)
open Reduction.MapMonad (mapHash mapHash_ofBytes answer_map_monad dealerKeyGen_map_monad
  signCodeword_map_monad treePath_map_monad)

variable {C : Committee}

/-! ## The quorum run over the image of a map -/

section Map

variable {m m' : Type → Type} [Monad m] [Monad m'] [LawfulMonad m] [LawfulMonad m']
  (φ : ∀ {β : Type}, m β → m' β)
  (map_pure : ∀ {β : Type} (b : β), φ (pure b) = pure b)
  (map_bind : ∀ {β γ : Type} (x : m β) (f : β → m γ), φ (x >>= f) = φ x >>= fun b => φ (f b))

include map_pure map_bind

omit [LawfulMonad m] [LawfulMonad m'] in
/-- The answers of a list of operators, over the image of the map. -/
theorem collect_map_monad {SecretKey β : Type} (zero : β) (ask : C.Party → SecretKey → m (Option β × SecretKey)) :
    ∀ (signers : List C.Party) (sk : SecretKey),
      φ (collect zero ask signers sk) = collect zero (fun i sk => φ (ask i sk)) signers sk
  | [], _ => map_pure _
  | i :: signers, sk => by
      simp only [collect, map_bind]
      refine bind_congr fun r => ?_
      rcases r with ⟨_ | a, sk⟩
      · exact map_pure _
      · simp only [map_bind, map_pure, collect_map_monad zero ask signers]

/-- The quorum run, over the image of the hash and of the operators. -/
theorem quorumRun_map_monad {SecretKey : Type} (hash : Hash C m)
    (answer : SecretKey → (request : Request C) → m (OperatorSpec C request × SecretKey))
    (publicParam : PublicParam) (sk : SecretKey) (J : C.Quorum) (leafIndex : LeafIndex) (message : Message) :
    φ (quorumRun hash answer publicParam sk J leafIndex message) =
      quorumRun (mapHash φ hash) (fun sk request => φ (answer sk request)) publicParam sk J leafIndex message := by
  simp only [quorumRun, map_bind]
  refine bind_congr fun r => ?_
  rcases r with ⟨_ | ⟨tree, _⟩, sk⟩
  · exact map_pure _
  dsimp only
  rw [map_bind]
  erw [collect_map_monad φ map_pure map_bind]
  refine bind_congr fun r => ?_
  rcases r with ⟨_ | round1, sk⟩
  · exact map_pure _
  dsimp only
  rw [map_bind, signCodeword_map_monad φ map_pure map_bind]
  refine bind_congr fun found => ?_
  rcases found with _ | ⟨randomizer, x⟩
  · exact map_pure _
  dsimp only
  rw [map_bind]
  erw [collect_map_monad φ map_pure map_bind]
  refine bind_congr fun r => ?_
  rcases r with ⟨_ | round2, _⟩
  · exact map_pure _
  dsimp only
  simp only [map_bind, HashSig.ofFnInOrder_map_monad φ map_pure map_bind, chain_map_monad φ map_pure map_bind]
  refine bind_congr fun ends => ?_
  split
  · exact map_pure _
  · simp only [map_bind, map_pure, treePath_map_monad φ map_pure map_bind]

end Map

/-! ## The hash of a table -/

/-- The hash calls with each byte query answered by the table `f`. -/
def tableHash (C : Committee) (f : QueryImpl HashSpec Id) : Hash C Id :=
  Hash.ofBytes (fun input => simulateQ f (queryLanes input : OracleComp HashSpec _))
    fun input => digestEquiv <$> (simulateQ f (HashSpec.query (listEquivByteArray.symm input)) : Id _)

/-- A value of `Id` as a computation with coins. -/
abbrev idProb {β : Type} (x : Id β) : ProbComp β := pure x.run

theorem idProb_pure {β : Type} (b : β) : idProb (pure b : Id β) = pure b := rfl

theorem idProb_bind {β γ : Type} (x : Id β) (f : β → Id γ) :
    idProb (x >>= f) = idProb x >>= fun b => idProb (f b) := by
  simp [idProb]

theorem simulateQ_table_liftM_prob (f : QueryImpl HashSpec Id) {β : Type} (oa : ProbComp β) :
    simulateQ (unifFwdAnswerImpl f) (liftM oa : OracleComp (unifSpec + HashSpec) β) = oa := by
  simp [unifFwdAnswerImpl, QueryImpl.simulateQ_add_liftM_left]

/-- The random-oracle hash, with each query answered by the table `f`, is the hash of `f`. -/
theorem mapHash_romHash (f : QueryImpl HashSpec Id) :
    mapHash (simulateQ (unifFwdAnswerImpl f)) (romHash C) = mapHash idProb (tableHash C f) := by
  rw [romHash, tableHash, mapHash_ofBytes _ (fun b => simulateQ_pure _ b) (fun x g => simulateQ_bind _ x g),
    mapHash_ofBytes _ idProb_pure idProb_bind]
  congr 1

theorem tableSim_pure (f : QueryImpl HashSpec Id) {β : Type} (b : β) :
    simulateQ (unifFwdAnswerImpl f) (pure b : OracleComp (unifSpec + HashSpec) β) = pure b :=
  simulateQ_pure _ b

theorem tableSim_bind (f : QueryImpl HashSpec Id) {β γ : Type} (x : OracleComp (unifSpec + HashSpec) β)
    (g : β → OracleComp (unifSpec + HashSpec) γ) :
    simulateQ (unifFwdAnswerImpl f) (x >>= g) =
      simulateQ (unifFwdAnswerImpl f) x >>= fun b => simulateQ (unifFwdAnswerImpl f) (g b) :=
  simulateQ_bind _ x g

/-! ## The support form -/

/-- The tail of an honest run after `KeyGen`, namely the quorum run and the verification. -/
def honestTail {m : Type → Type} [Monad m] (hash : Hash C m) (dealer : Dealer C) (J : C.Quorum)
    (leafIndex : LeafIndex) (message : Message) : m (Option Bool) := do
  match ← quorumRun hash (answer hash) dealer.publicParam (initialState dealer) J leafIndex message with
  | .ok none => return none
  | .error () => return some false
  | .ok (some σ) => some <$> verifyWith hash.lanes ⟨dealer.top.root, dealer.publicParam⟩ message σ

theorem honestRun_eq {ι : Type} {hs : OracleSpec ι} (hash : Hash C (OracleComp (unifSpec + hs))) (J : C.Quorum)
    (leafIndex : LeafIndex) (message : Message) :
    honestRun (scheme C hash) hash J leafIndex message =
      dealerKeyGen hash >>= fun dealer => honestTail hash dealer J leafIndex message := by
  simp only [honestRun, scheme, bind_assoc, pure_bind]
  rfl

/-- The tail of an honest run with the hash answered by a table. -/
theorem simulateQ_honestTail (f : QueryImpl HashSpec Id) (dealer : Dealer C) (J : C.Quorum) (leafIndex : LeafIndex)
    (message : Message) :
    simulateQ (unifFwdAnswerImpl f) (honestTail (romHash C) dealer J leafIndex message) =
      pure (honestTail (tableHash C f) dealer J leafIndex message).run := by
  have hans : (fun sk request => simulateQ (unifFwdAnswerImpl f) (answer (romHash C) sk request)) =
      fun sk request => idProb (answer (tableHash C f) sk request) := by
    funext sk request
    rw [answer_map_monad _ (tableSim_pure f) (tableSim_bind f), mapHash_romHash,
      answer_map_monad idProb idProb_pure idProb_bind]
  rw [honestTail, honestTail, tableSim_bind, quorumRun_map_monad _ (tableSim_pure f) (tableSim_bind f), hans,
    mapHash_romHash, ← quorumRun_map_monad idProb idProb_pure idProb_bind, idProb, pure_bind, Id.run_bind]
  generalize (quorumRun (tableHash C f) (answer (tableHash C f)) dealer.publicParam (initialState dealer) J
    leafIndex message).run = r
  rcases r with ⟨⟨⟩⟩ | _ | σ
  · exact tableSim_pure f _
  · exact tableSim_pure f _
  · rw [simulateQ_map, verifyWith_map_monad _ (tableSim_pure f) (tableSim_bind f)]
    change some <$> verifyWith (mapHash (simulateQ (unifFwdAnswerImpl f)) (romHash C)).lanes _ message σ = _
    rw [mapHash_romHash]
    change some <$> verifyWith (fun x => idProb ((tableHash C f).lanes x)) _ message σ = _
    rw [← verifyWith_map_monad idProb idProb_pure idProb_bind, idProb]
    exact LawfulApplicative.map_pure _ _

/-- A run in the model `romFrom cache` is a lazy run from `cache`. -/
theorem runIn_romFrom {α : Type} (cache : HashSpec.QueryCache) (oa : OracleComp (unifSpec + HashSpec) α) :
    runIn (romFrom cache) oa = (simulateQ HashSpec.romImpl oa).run' cache :=
  pure_bind _ _

end ThresholdLeanXmss.Tsig
