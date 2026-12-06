module

public import ThresholdLeanXmssDkg.Proofs.Dealer.GuardedContinuation

/-!
# The auxiliary oracle in the ideal process and the dealer hybrid

The signing oracle lifted to the stream world has the law of the hybrid oracle after projecting
out the game log.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {E : Type}

section Lift

variable {ι : Type} {hs : OracleSpec ι}

/-- The lift of a step of a keyed oracle to the world with the stream oracle. It never calls that
oracle. -/
def liftKeyed {α : Type} (oa : KeyM hs C α) : KeyM (StreamWorld hs C) C α :=
  simulateQ (fun t => match t with
    | .inl (.inl n) => query (spec := (unifSpec + StreamWorld hs C) + KeySpec C) (.inl (.inl n))
    | .inl (.inr x) => query (spec := (unifSpec + StreamWorld hs C) + KeySpec C) (.inl (.inr (.inl x)))
    | .inr k => query (spec := (unifSpec + StreamWorld hs C) + KeySpec C) (.inr k)) oa

/-- The key calls of `hiddenHash` on a lifted step are the lift of the key calls of the real hash. -/
private theorem simulateQ_keyImpl_liftKeyed (real : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)
    (held : Held C) {α : Type} (oa : KeyM hs C α) :
    simulateQ (keyImpl (hiddenHash real D).toHash held) (liftKeyed oa) =
      Dkg.liftStreams (simulateQ (keyImpl real.toHash held) oa) := by
  unfold liftKeyed Dkg.liftStreams
  rw [QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => rfl),
    QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => rfl)]
  congr 1
  funext t
  rcases t with (n | x) | (⟨i, T, x⟩ | ⟨i, j, x, message, J⟩)
  · rfl
  · rfl
  · rcases hk : held.keys i with _ | keys <;> simp [keyImpl, hk, hiddenHash, Dkg.liftStreams]
  · rcases hk : held.keys i with _ | keys <;> simp [keyImpl, hk, hiddenHash, Dkg.liftStreams]

/-- A run with a state that maps by `f` step by step to the state of another run is that run. -/
private theorem run_simulateQ_map_eq {κ : Type} {spec : OracleSpec κ} {m : Type → Type} [Monad m]
    [LawfulMonad m] {S₁ S₂ : Type} (impl₁ : QueryImpl spec (StateT S₁ m))
    (impl₂ : QueryImpl spec (StateT S₂ m)) (f : S₁ → S₂)
    (h : ∀ t s, (fun p => (p.1, f p.2)) <$> (impl₁ t).run s = (impl₂ t).run (f s)) {α : Type}
    (oa : OracleComp spec α) (s : S₁) :
    (fun p => (p.1, f p.2)) <$> (simulateQ impl₁ oa).run s = (simulateQ impl₂ oa).run (f s) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_bind, map_bind]
    rw [← h t s, bind_map_left]
    exact congrArg _ (funext fun z => ih z.1 z.2)

end Lift

section Bridge

variable (aes : Aes) (D : Coalition C)

/-- **`signAux` commutes with the lift to the stream world**. On the lanes of `hiddenHash`,
each answer of `signAux` is the lift of its answer on the lanes of the real hash. The
functions of the signing are generic in their monad and read the hash only by `lanes`. -/
def SignAuxLiftsStreams : Prop :=
  ∀ (pub : HeldPublic C) (st : SignState C) (x : SignQuery C),
    (signAux (hiddenHash (romHash C aes) D).toHash.lanes D).answer pub st x =
      liftKeyed ((signAux (romHash C aes).toHash.lanes D).answer pub st x)

variable {aes D}

private theorem map_fst_pair {m : Type → Type} [Monad m] [LawfulMonad m] {α β γ : Type}
    (x : m (α × β)) (g : α → γ) :
    (fun r : α × β × γ => (r.1, r.2.1)) <$> ((fun y : α × β => (y.1, y.2, g y.1)) <$> x) = x := by
  rw [Functor.map_map]
  exact id_map x

/-- With `SignAuxLiftsStreams`, an answer of `signHybridAux` without the log of the game is the
answer of the lifted signing oracle. -/
private theorem signHybridAux_answer (natural : SignAuxLiftsStreams aes D) (held : Held C) (s : SignSide C)
    (x : SignQuery C) :
    (fun r => (r.1, r.2.1)) <$> (signHybridAux aes D).answer held s x =
      (signOracle (romHash C aes).toHash D).liftStreams.answer held s.1 x := by
  have key : ∀ x : SignQuery C, simulateQ (keyImpl (hiddenHash (romHash C aes) D).toHash held)
      ((signAux (hiddenHash (romHash C aes) D).toHash.lanes D).answer held.public s.1 x) =
        Dkg.liftStreams (simulateQ (keyImpl (romHash C aes).toHash held)
          ((signAux (romHash C aes).toHash.lanes D).answer held.public s.1 x)) := fun x =>
    (congrArg _ (natural held.public s.1 x)).trans (simulateQ_keyImpl_liftKeyed _ _ _ _)
  refine Eq.trans ?_ (key x)
  cases x with
  | request r => exact map_fst_pair (m := OracleComp (unifSpec + StreamWorld HashSpec C)) _ _
  | top r => exact map_fst_pair (m := OracleComp (unifSpec + StreamWorld HashSpec C)) _ fun _ => s.2
  | test forgery =>
    simp [signHybridAux, signAux, map_eq_bind_pure_comp]
    rfl

variable (circuits : RowCircuits) (settings : Settings) (ceremonies : ℕ)
  (program : ℕ → Tree → OracleComp (unifSpec + StreamWorld HashSpec C)
    (C.Party → PartyM (StreamWorld HashSpec C) C E RealSpec GenTree))
  (monitor : (C.Party → Option (Tsig.Keys C)) → Tree → (C.Party → Option GenTree) →
    OracleComp (unifSpec + StreamWorld HashSpec C) Bool)
  (net : NetAdversary (StreamWorld HashSpec C) C E)
  (main : OracleComp ((unifSpec + StreamWorld HashSpec C) +
    ((CeremonySpec C + SignSpec C) + StateSpec net.State)) Bool)

/-- With `SignAuxLiftsStreams`, each program of `main` on the oracles of the ideal process with
`signHybridAux` gives, without the log of the game, the run with the lifted signing oracle. -/
theorem deliveredImpl_signHybridAux (natural : SignAuxLiftsStreams aes D) {α : Type}
    (oa : OracleComp ((unifSpec + StreamWorld HashSpec C) +
      ((CeremonySpec C + SignSpec C) + StateSpec net.State)) α)
    (s : CeremonyState C net.State (SignSide C)) :
    (fun p => (p.1, mapAux Prod.fst p.2)) <$>
        (simulateQ (deliveredImpl publicRoles (hiddenHash (romHash C aes) D) circuits settings D
          ceremonies program monitor
          (⟨net, main⟩ : CeremonyAdversary (StreamWorld HashSpec C) C E (signHybridAux aes D))) oa).run s =
      (simulateQ (deliveredImpl publicRoles (hiddenHash (romHash C aes) D) circuits settings D
          ceremonies program monitor
          (⟨net, main⟩ : CeremonyAdversary (StreamWorld HashSpec C) C E
            (signOracle (romHash C aes).toHash D).liftStreams)) oa).run (mapAux Prod.fst s) := by
  refine run_simulateQ_map_eq _ _ _ (fun t s => ?_) oa s
  rcases t with t | (tree | x) | (_ | state)
  · rw [deliveredImpl_coin]
    erw [deliveredImpl_coin]
    simp only [mapAux, StateT.run_lift, map_bind, map_pure]
    rfl
  · exact deliveredRequest_mapAux publicRoles _ circuits settings D ceremonies program monitor _ net
      tree s
  · rw [deliveredImpl_auxQuery, auxRequest_run, Functor.map_map]
    erw [deliveredImpl_auxQuery, auxRequest_run]
    erw [← signHybridAux_answer natural, Functor.map_map]
    rfl
  · rfl
  · rfl

end Bridge

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing
