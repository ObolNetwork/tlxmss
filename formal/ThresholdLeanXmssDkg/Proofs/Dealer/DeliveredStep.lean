module

public import ThresholdLeanXmssDkg.Proofs.Dealer.DeliveredStream

/-!
# Delivered and simulated ceremonies

A ceremony delivered by the dealer and a ceremony simulated by the forger have the same law
under the state map when the dealer trees agree on the settled output.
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

/-- The simulated ceremony retains the network state of the delivered ceremony, uses the
supplied held keys and discards the auxiliary state. -/
def forgerStateOf {σ α : Type} (keys : C.Party → Option (Tsig.Keys C)) (s : CeremonyState C σ α) :
    CeremonyState C σ Unit :=
  ⟨s.adversary, ⟨keys, s.held.kept⟩, s.flag, ()⟩

section Step

variable (circuits : RowCircuits) (settings : Settings) (D : Coalition C) (ceremonies : ℕ)
  {good : World HashSpec C → Prop}

/-- A ceremony on the public roles with the programs `progL`, with the state map
`forgerStateOf`, has the law of the ceremony with the programs `progR`, when the held keys
of the two states have the same public parameters. -/
private theorem ceremonyRequest_lawEq_forgerStateOf {α : Type}
    (hash : Hash C (OracleComp (unifSpec + StreamWorld HashSpec C)))
    (progL progR : ℕ → Tree → OracleComp (unifSpec + StreamWorld HashSpec C)
      (C.Party → PartyM (StreamWorld HashSpec C) C E RealSpec GenTree))
    (keys : C.Party → Option (Tsig.Keys C)) (A : NetAdversary (StreamWorld HashSpec C) C E)
    (tree : Tree) (hprog : ∀ session, LawEq good (progL session tree) (progR session tree))
    (s : CeremonyState C A.State α)
    (hparam : ∀ i, (s.held.keys i).map (·.publicParam) = (keys i).map (·.publicParam)) :
    LawEq good ((fun p => (p.1, forgerStateOf keys p.2)) <$>
        (ceremonyRequest publicRoles hash circuits settings D ceremonies progL noBaseMonitor.tree A
          tree).run s)
      ((ceremonyRequest publicRoles hash circuits settings D ceremonies progR noBaseMonitor.tree A
        tree).run (forgerStateOf keys s)) := by
  have vote : ∀ (outputs : C.Party → Option GenTree),
      (fun i => (outputs i).bind fun t => (s.held.keys i).map fun k =>
        genVote hash k.publicParam tree t) =
      (fun i => (outputs i).bind fun t => ((forgerStateOf keys s).held.keys i).map fun k =>
        genVote hash k.publicParam tree t) := by
    intro outputs
    funext i
    rcases outputs i with _ | t
    · rfl
    · have h := congrArg (Option.map fun p => genVote hash p tree t) (hparam i)
      simp only [Option.map_map, Function.comp_def] at h
      simpa [forgerStateOf] using h
  simp only [ceremonyRequest, StateT.run_bind, StateT.run_get, pure_bind]
  by_cases hlen : s.held.kept.length < ceremonies
  · have hlen' : (forgerStateOf keys s).held.kept.length < ceremonies := hlen
    rw [ite_eq_left hlen, ite_eq_left hlen']
    simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure, bind_assoc,
      pure_bind, map_bind, map_pure, ← vote]
    refine (LawEq.of_eq ?_).trans ((hprog _).bind_left _)
    · rfl
  · have hlen' : ¬ (forgerStateOf keys s).held.kept.length < ceremonies := hlen
    rw [ite_eq_right hlen, ite_eq_right hlen']
    simp only [StateT.run_pure, map_pure]
    exact LawEq.refl _ _

variable (aes : Aes) [Field E] [Algebra Bit E] (K : Constants C E)

/-- The programs of the dealer have the law of the programs of the forger, in each world in which
the tree of the dealer is the settled tree `t` of the forger. -/
private theorem dealerCeremonyParties_lawEq_forgerParties (dealt seeds : C.Term → Seed)
    (keys : C.Party → Option (Tsig.Keys C)) (data : Dealt C) (tree : Tree) (t : GenTree)
    (hdata : data.tree tree = some t)
    (settled : ∀ w, good w → Settled w (dealerTree (hiddenHash (romHash C aes) D).toHash
      (gameParam D keys) dealt tree) t) (session : ℕ) :
    LawEq good (dealerCeremonyParties (hiddenHash (romHash C aes) D) K circuits settings D dealt
        seeds keys session tree)
      (forgerParties (byteWorld aes) D K circuits settings data seeds keys session tree) := by
  unfold dealerCeremonyParties forgerParties
  rw [hdata]
  exact LawEq.bind_settled settled _

/-- If the two dealer trees are settled at the same forger tree, mapping the state of a
delivered ceremony gives the law of the simulated ceremony. -/
theorem deliveredRequest_lawEq_forgerCeremony {α : Type} (up : ∀ w w', good w → w ≤ w' → good w')
    (dealt seeds : C.Term → Seed) (keys held : C.Party → Option (Tsig.Keys C)) (data : Dealt C)
    (A : NetAdversary (StreamWorld HashSpec C) C E) (tree : Tree) (t : GenTree)
    (hdata : data.tree tree = some t)
    (settledProgram : ∀ w, good w → Settled w (dealerTree (hiddenHash (romHash C aes) D).toHash
      (gameParam D keys) dealt tree) t)
    (settledHeld : ∀ w, good w → Settled w (dealerTree (hiddenHash (romHash C aes) D).toHash
      (gameParam D held) (gameSeeds D held) tree) t)
    (hparam : ∀ i, (held i).map (·.publicParam) = (keys i).map (·.publicParam))
    (s : CeremonyState C A.State α) (hheld : s.held.keys = held) :
    LawEq good ((fun p => (p.1, forgerStateOf keys p.2)) <$>
        (deliveredRequest publicRoles (hiddenHash (romHash C aes) D) circuits settings D ceremonies
          (dealerCeremonyParties (hiddenHash (romHash C aes) D) K circuits settings D dealt seeds keys)
          noBaseMonitor.tree A tree).run s)
      ((forgerCeremonyWith circuits settings D ceremonies publicRoles
          ((byteWorld aes).emulatedHash D)
          (forgerParties (byteWorld aes) D K circuits settings data seeds keys) data A tree).run
        (forgerStateOf keys s)) := by
  have ceremony := ceremonyRequest_lawEq_forgerStateOf circuits settings D ceremonies
    (hiddenHash (romHash C aes) D)
    (dealerCeremonyParties (hiddenHash (romHash C aes) D) K circuits settings D dealt seeds keys)
    (forgerParties (byteWorld aes) D K circuits settings data seeds keys) keys A tree
    (dealerCeremonyParties_lawEq_forgerParties circuits settings D aes K dealt seeds keys data tree t
      hdata settledProgram) s (hheld ▸ hparam)
  subst hheld
  simp only [deliveredRequest, forgerCeremonyWith, StateT.run_bind, StateT.run_get, pure_bind, hdata]
  by_cases hlen : s.held.kept.length < ceremonies
  · have hlen' : (forgerStateOf keys s).held.kept.length < ceremonies := hlen
    simp only [hlen, hlen', ite_true]
    have step := LawEq.bind up ceremony
      (g := fun (x : (C.Party → Option GenTree) × CeremonyState C A.State Unit) => (pure (deliver D t x.1, ({ x.2 with held := ⟨x.2.held.keys,
        (tree, deliver D t x.1) :: x.2.held.kept.tail⟩ } : CeremonyState C A.State Unit)) :
          OracleComp (unifSpec + StreamWorld HashSpec C) _))
      fun (x : (C.Party → Option GenTree) × CeremonyState C A.State Unit) =>
        LawEq.bind_settled settledHeld (fun reference => pure (deliver D reference x.1,
        ({ x.2 with held := ⟨x.2.held.keys, (tree, deliver D reference x.1) :: x.2.held.kept.tail⟩ } :
          CeremonyState C A.State Unit)))
    refine (LawEq.of_eq ?_).trans (step.trans (LawEq.of_eq ?_))
    · simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure, map_bind,
        bind_assoc, pure_bind, map_pure, bind_map_left]
      rfl
    · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
      rfl
  · have hlen' : ¬ (forgerStateOf keys s).held.kept.length < ceremonies := hlen
    simp only [hlen, hlen', ↓reduceIte, StateT.run_pure, Prod.mk.eta, bind_pure]
    exact ceremony

end Step

section Pair

variable {ι₀ : Type} {spec₀ : OracleSpec ι₀} {m : Type → Type} [Monad m] [LawfulMonad m]
  {σ₁ σ₂ : Type}

/-- A handler with two state layers as a handler on the pair of the two states. -/
def pairStateImpl (inner : QueryImpl spec₀ (StateT σ₁ (StateT σ₂ m))) :
    QueryImpl spec₀ (StateT (σ₁ × σ₂) m) := fun t =>
  StateT.mk fun p => (fun z => (z.1.1, (z.1.2, z.2))) <$> ((inner t).run p.1).run p.2

/-- A run with two state layers is the run on the pair of the states. -/
theorem run_run_simulateQ_pairStateImpl (inner : QueryImpl spec₀ (StateT σ₁ (StateT σ₂ m)))
    {α : Type} (oa : OracleComp spec₀ α) (s₁ : σ₁) (s₂ : σ₂) :
    ((simulateQ inner oa).run s₁).run s₂ =
      (fun z => ((z.1, z.2.1), z.2.2)) <$> (simulateQ (pairStateImpl inner) oa).run (s₁, s₂) := by
  induction oa using OracleComp.inductionOn generalizing s₁ s₂ with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, pairStateImpl, StateT.run_mk,
      map_bind, bind_map_left, ih]

end Pair

section Flat

variable (aes : Aes) (D : Coalition C) [Field E] [Algebra Bit E] (K : Constants C E)
  (circuits : RowCircuits) (settings : Settings) (ceremonies : ℕ)

/-- The operators of the forgery game with top sessions, with the log in the state, beside the two
copies of the stream world on the stream world. -/
abbrev dealtSide (top : GenTree) :
    QueryImpl (UnivSpec C) (StateT (Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C))
      (OracleComp (unifSpec + StreamWorld HashSpec C))) :=
  streamSideImpl publicCopies (writerStateImpl (dealtOperators D top))

/-- **Forger handler in the stream world**. Interpret `univForgerImpl` on `dealtSide` with the
forger state and the forgery game state as a pair. -/
def flatForgerImpl (top : GenTree) (data : Dealt C) (seeds : C.Term → Seed)
    (keys : C.Party → Option (Tsig.Keys C)) (A : DkgForger HashSpec C E) :
    QueryImpl ((unifSpec + HashSpec) + ((CeremonySpec C + (Tsig.OperatorSpec C + TopSessionSpec C)) +
        StateSpec A.net.State))
      (StateT (CeremonyState C A.net.State Unit ×
        (Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C)))
        (OracleComp (unifSpec + StreamWorld HashSpec C))) :=
  pairStateImpl fun q => StateT.mk fun s =>
    simulateQ (dealtSide D top) ((univForgerImpl aes D K circuits settings ceremonies data seeds keys A
      q).run s)

/-- The universal forger on `dealtSide` is the tree requests, then the forger of the adversary on
the flat handler. -/
theorem run_simulateQ_dealtSide_univForger (top : GenTree) (A : DkgForger HashSpec C E)
    (state : A.net.State) (keys : C.Party → Option (Tsig.Keys C)) (ok : Bool) (pub : TopPublic C)
    (p : Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C)) :
    (simulateQ (dealtSide D top) (univForger C aes D K circuits settings ceremonies A state keys ok
        pub)).run p =
      (simulateQ (dealtSide D top) (treeUniv (C := C))).run p >>= fun z =>
        (fun y => (y.1, y.2.2)) <$> (simulateQ (flatForgerImpl aes D K circuits settings ceremonies top
          ⟨pub.coalition, z.1, pub.top, fun _ => ⟨0, 0⟩⟩ (gameSeeds D (committed ok keys))
          (committed ok keys) A) A.main).run (ceremonySeedState D state keys ok (), z.2) := by
  unfold univForger
  simp only [simulateQ_bind, StateT.run_bind]
  refine bind_congr fun z => ?_
  rw [StateT.run'_eq, simulateQ_map, StateT.run_map, simulateQ_StateT_compose _ _
    (fun q => StateT.mk fun s => simulateQ (dealtSide D top) ((univForgerImpl aes D K circuits settings
      ceremonies ⟨pub.coalition, z.1, pub.top, fun _ => ⟨0, 0⟩⟩ (gameSeeds D (committed ok keys))
      (committed ok keys) A q).run s)) (fun _ _ => rfl), run_run_simulateQ_pairStateImpl]
  simp only [Functor.map_map]
  rfl

end Flat

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing
