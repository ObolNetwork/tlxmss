module

public import ThresholdLeanXmssDkg.Proofs.Dealer.HybridBridge
public import ThresholdLeanXmssDkg.Proofs.IdealProcess.Seed

/-!
# Initial state of the dealer hybrid

A settled top tree and a corruption log that releases just the coalition establish the invariant
at the start of the ceremonies.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {E : Type}

section Start

variable {aes : Aes} {D : Coalition C} {keys : C.Party → Option (Tsig.Keys C)}
  {param : PublicParam} {seeds : C.Term → Seed} {stD : GenTree → Tsig.SignerState C}

/-- With no kept ceremony, the state `SignState.init` and a log of the game that releases only
the coalition, `MainGood` holds in each world where the top tree of the dealer is settled. -/
theorem mainGood_start {σ : Type} (s : CeremonyState C σ (SignState C))
    (log : QueryLog (Tsig.OperatorSpec C)) (hkeys : s.held.keys = keys) (hkept : s.held.kept = [])
    (haux : s.aux = SignState.init) (hparam : ∀ top, (stD top).dealer.publicParam = param)
    (hseeds : ∀ top, (stD top).dealer.seeds = seeds) (hlog : LogRelated D SignState.init log)
    (hsigners : ∀ leafIndex message i, i ∈ Tsig.signersAt log leafIndex message → i ∈ D.1)
    (top : GenTree) (w : World HashSpec C)
    (settled : Settled w (dealerTree (hiddenHash (romHash C aes) D).toHash param seeds .top) top) :
    MainGood aes D keys (stD top) top ⟨s.adversary, s.held, s.flag, (s.aux, log)⟩ w := by
  have none : ∀ tree, heldTree D s.held.public tree = none := fun tree => by
    simp [heldTree, Held.public, hkept]
  refine ⟨hkeys, by rw [hparam, hseeds]; exact settled, fun gen h => ?_, fun b gen h => ?_,
    fun b t ρ h => ?_, fun b h => ?_, haux ▸ hlog, fun leafIndex message i hi hiD => ?_⟩
  · simp [none] at h
  · simp [none] at h
  · simp [haux, SignState.init] at h
  · simp [haux, SignState.init] at h
  · exact absurd (hsigners leafIndex message i hi) hiD

end Start

section Goal

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (circuits : RowCircuits)
  (settings : Settings) (ceremonies : ℕ)

/-- The hybrid forger runs the lifted ceremony adversary with the game log beside the signing
oracle. -/
def DkgForger.toHybrid (D : Coalition C) (A : DkgForger HashSpec C E) :
    CeremonyAdversary (StreamWorld HashSpec C) C E (signHybridAux aes D) :=
  ⟨(A.toCeremony (romHash C aes).toHash D).liftStreams.net,
    (A.toCeremony (romHash C aes).toHash D).liftStreams.main⟩

/-- **Ideal seed forgery bound for the hybrid forger**. The compared ideal game uses
`DkgForger.toHybrid` and its auxiliary log. -/
def IdealSeedFreeHybridIsTop : Prop :=
  ∀ (D : Coalition C) (A : DkgForger HashSpec C E) (q : ℕ),
    DkgForgerHashBounded circuits settings ceremonies A q →
      streamAccepts (baseCache Th)
          (seedPhaseIdeal aes D A.net >>=
            idealRest (hiddenHash (romHash C aes) D) K circuits settings D ceremonies
              (A.toHybrid aes D)) ≤
        accepts (baseCache Th) (topForgeryGame (Tsig.romHash C) D
            (dkgReductionTop D K circuits settings ceremonies aes A)) +
          seedFreeForgeryError C q

omit [Fintype E] [DecidableEq E] in
/-- The rest of the ideal process with `DkgForger.toHybrid` is the rest of the ideal process with
the lifted `DkgForger.toCeremony`, with `SignAuxLiftsStreams`. -/
theorem idealRest_toHybrid (D : Coalition C) (natural : SignAuxLiftsStreams aes D)
    (A : DkgForger HashSpec C E) (z : A.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) :
    idealRest (hiddenHash (romHash C aes) D) K circuits settings D ceremonies (A.toHybrid aes D) z =
      idealRest (hiddenHash (romHash C aes) D) K circuits settings D ceremonies
        (A.toCeremony (romHash C aes).toHash D).liftStreams z := by
  obtain ⟨state, keys, ok⟩ := z
  simp only [idealRest]
  refine bind_congr fun fresh => bind_congr fun pairs => ?_
  have h := congrArg (fun x => (·.1) <$> x) (deliveredImpl_signHybridAux circuits settings
    ceremonies
    (dealerCeremonyParties (hiddenHash (romHash C aes) D) K circuits settings D
      (gameSeeds D (committed ok fun i => (keys i).map (ThresholdLeanXmss.Mpc.hiddenKeys D fresh pairs i)))
      (gameSeeds D (committed ok keys)) (committed ok keys))
    noBaseMonitor.tree (A.toCeremony (romHash C aes).toHash D).liftStreams.net
    (A.toCeremony (romHash C aes).toHash D).liftStreams.main natural
    (A.toCeremony (romHash C aes).toHash D).liftStreams.main
    (ceremonySeedState D state (fun i => (keys i).map (ThresholdLeanXmss.Mpc.hiddenKeys D fresh pairs i)) ok
      (SignState.init, [])))
  simp only [Functor.map_map] at h
  exact h

omit [Fintype E] [DecidableEq E] in
/-- If the signing oracle commutes with the lift for each coalition, the hybrid forgery bound
gives the bound for the ideal process. -/
theorem idealSeedFreeForgeryIsTop_of_hybrid (natural : ∀ D : Coalition C, SignAuxLiftsStreams aes D)
    (hybrid : IdealSeedFreeHybridIsTop aes Th K circuits settings ceremonies) :
    IdealSeedFreeForgeryIsTop aes Th K circuits settings ceremonies := by
  intro D A q hq
  have h := hybrid D A q hq
  have rest : idealRest (hiddenHash (romHash C aes) D) K circuits settings D ceremonies
      (A.toHybrid aes D) = idealRest (hiddenHash (romHash C aes) D) K circuits settings D ceremonies
        (A.toCeremony (romHash C aes).toHash D).liftStreams :=
    funext (idealRest_toHybrid aes K circuits settings ceremonies D (natural D) A)
  rw [rest] at h
  exact h

end Goal

section Abort

/-- A run of a program on an oracle whose steps keep a property of the state keeps it. -/
private theorem support_simulateQ_run_keep {κ ι' : Type} {spec : OracleSpec κ} {spec' : OracleSpec ι'}
    {σ : Type} (impl : QueryImpl spec (StateT σ (OracleComp spec'))) (P : σ → Prop)
    (keep : ∀ t s, P s → ∀ p ∈ support ((impl t).run s), P p.2) {α : Type} :
    ∀ (oa : OracleComp spec α) (s : σ), P s → ∀ p ∈ support ((simulateQ impl oa).run s), P p.2 := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s hs p hp
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact hs
  | query_bind t k ih =>
    intro s hs p hp
    have split : (simulateQ impl (liftM (OracleSpec.query t) >>= k)).run s =
        (impl t).run s >>= fun p => (simulateQ impl (k p.1)).run p.2 := by simp
    rw [split] at hp
    obtain ⟨p₁, hp₁, hp⟩ := (mem_support_bind_iff _ _ _).1 hp
    exact ih p₁.1 p₁.2 (keep t s hs p₁ hp₁) p hp

/-- A run that keeps a property of the state and whose last step loses from each state with the
property loses. -/
theorem support_simulateQ_bind_run_false {κ ι' : Type} {spec : OracleSpec κ} {spec' : OracleSpec ι'}
    {σ : Type} (impl : QueryImpl spec (StateT σ (OracleComp spec'))) (P : σ → Prop)
    (keep : ∀ t s, P s → ∀ p ∈ support ((impl t).run s), P p.2) {β : Type} (oa : OracleComp spec β)
    (k : β → OracleComp spec Bool) (s : σ) (hs : P s)
    (last : ∀ b s, P s → ∀ p ∈ support ((simulateQ impl (k b)).run s), p.1 = false) :
    ∀ p ∈ support ((simulateQ impl (oa >>= k)).run s), p.1 = false := by
  intro p hp
  rw [simulateQ_bind, StateT.run_bind] at hp
  obtain ⟨q, hq, hp⟩ := (mem_support_bind_iff _ _ _).1 hp
  exact last q.1 q.2 (support_simulateQ_run_keep impl P keep oa s hs q hq) p hp

variable {aes : Aes} {D : Coalition C} (circuits : RowCircuits) (settings : Settings)
  (ceremonies : ℕ)
  (program : ℕ → Tree → OracleComp (unifSpec + StreamWorld HashSpec C)
    (C.Party → PartyM (StreamWorld HashSpec C) C E RealSpec GenTree))
  (monitor : (C.Party → Option (Tsig.Keys C)) → Tree → (C.Party → Option GenTree) →
    OracleComp (unifSpec + StreamWorld HashSpec C) Bool)

/-- A ceremony of the ideal process keeps the held keys. -/
private theorem deliveredRequest_keys {α : Type} (A : NetAdversary (StreamWorld HashSpec C) C E)
    (tree : Tree) (s : CeremonyState C A.State α) :
    ∀ p ∈ support ((deliveredRequest publicRoles (hiddenHash (romHash C aes) D) circuits settings D
      ceremonies program monitor A tree).run s), p.2.held.keys = s.held.keys := by
  intro p hp
  unfold deliveredRequest at hp
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
  obtain ⟨q, hq, hp⟩ := (mem_support_bind_iff _ _ _).1 hp
  by_cases h : s.held.kept.length < ceremonies
  · obtain ⟨hheld, -⟩ := ceremonyRequest_kept circuits settings D ceremonies program monitor
      (hash := hiddenHash (romHash C aes) D) A tree s h q hq
    simp only [h, ite_true, StateT.run_bind, StateT.run_lift, publicRoles, StateT.run_modify,
      StateT.run_pure, bind_assoc, pure_bind] at hp
    obtain ⟨r, -, hp⟩ := (mem_support_bind_iff _ _ _).1 hp
    simp only [support_pure, Set.mem_singleton_iff] at hp
    subst hp
    simp [hheld]
  · rw [ceremonyRequest_of_not_lt (hash := hiddenHash (romHash C aes) D) publicRoles circuits
      settings D ceremonies program monitor A tree s h] at hq
    simp only [support_pure, Set.mem_singleton_iff] at hq
    subst hq
    simp [h] at hp
    subst hp
    rfl

/-- Each step of the ideal process keeps the held keys. -/
theorem deliveredImpl_keys {X : AuxOracle (StreamWorld HashSpec C) C}
    (A : CeremonyAdversary (StreamWorld HashSpec C) C E X)
    (t : ((unifSpec + StreamWorld HashSpec C) + ((CeremonySpec C + X.spec) + StateSpec A.net.State)).Domain)
    (s : CeremonyState C A.net.State X.State) :
    ∀ p ∈ support ((deliveredImpl publicRoles (hiddenHash (romHash C aes) D) circuits settings D
      ceremonies program monitor A t).run s), p.2.held.keys = s.held.keys := by
  intro p hp
  rcases t with t | (tree | x) | (_ | state)
  · rw [deliveredImpl_coin] at hp
    simp only [StateT.run_lift, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff] at hp
    obtain ⟨_, -, rfl⟩ := hp
    rfl
  · exact deliveredRequest_keys circuits settings ceremonies program monitor A.net tree s p hp
  · rw [deliveredImpl_auxQuery, auxRequest_run, support_map] at hp
    obtain ⟨_, -, rfl⟩ := hp
    rfl
  · rw [deliveredImpl_read] at hp
    simp at hp
    subst hp
    rfl
  · rw [deliveredImpl_write] at hp
    simp at hp
    subst hp
    rfl

end Abort

section AbortGame

variable [Field E] [Algebra Bit E] {aes : Aes} {D : Coalition C} (K : Constants C E)
  (circuits : RowCircuits) (settings : Settings) (ceremonies : ℕ)

/-- With no held keys, the forgery test of `signOracle` loses. -/
theorem signOracle_test_of_keys {σ : Type} (s : CeremonyState C σ (SignState C))
    (hkeys : ∀ i, i ∉ D.1 → s.held.keys i = none) (forgery : Tsig.Forgery) :
    ∀ p ∈ support ((auxRequest publicRoles (signOracle (romHash C aes).toHash D).liftStreams
      (.test forgery)).run s), p.1 = false := by
  intro p hp
  have hparam : heldParam D s.held.public = none := by
    unfold heldParam
    rw [List.find?_eq_none.2 fun i _ => by simpa [Held.public] using fun hi => hkeys i hi]
    rfl
  erw [auxRequest_run] at hp
  simp [signAux, signTest, hparam, Dkg.liftStreams] at hp
  obtain ⟨_, rfl⟩ := hp
  rfl

omit [Field E] [Algebra Bit E] in
/-- The lifted forger ends with the forgery test. -/
theorem toCeremony_liftStreams_main (A : DkgForger HashSpec C E) :
    ∃ (oa : OracleComp ((unifSpec + StreamWorld HashSpec C) + ((CeremonySpec C +
        (signOracle (romHash C aes).toHash D).liftStreams.spec) +
          StateSpec (A.toCeremony (romHash C aes).toHash D).liftStreams.net.State)) Tsig.Forgery) (k : Tsig.Forgery → OracleComp ((unifSpec + StreamWorld HashSpec C) + ((CeremonySpec C +
        (signOracle (romHash C aes).toHash D).liftStreams.spec) +
          StateSpec (A.toCeremony (romHash C aes).toHash D).liftStreams.net.State)) Bool),
      (A.toCeremony (romHash C aes).toHash D).liftStreams.main = oa >>= k ∧
      ∀ {m : Type → Type} [Monad m] [LawfulMonad m] (impl : QueryImpl ((unifSpec + StreamWorld HashSpec C) + ((CeremonySpec C +
        (signOracle (romHash C aes).toHash D).liftStreams.spec) +
          StateSpec (A.toCeremony (romHash C aes).toHash D).liftStreams.net.State)) m) (forgery : Tsig.Forgery),
        simulateQ impl (k forgery) = impl (.inr (.inl (.inr (SignQuery.test forgery)))) :=
  ⟨_, _, Eq.trans (show _ = simulateQ _ (_ >>= _) from rfl) (simulateQ_bind _ _ _),
    fun impl _ => (congrArg (simulateQ impl) (simulateQ_HasQuery_query _ _)).trans
      (simulateQ_HasQuery_query impl _)⟩

end AbortGame

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing
