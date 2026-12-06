module

public import ThresholdLeanXmssDkg.Proofs.Dealer.DeliveredStep

/-!
# The two mains of the rest on one query each

The main of the dealer hybrid is the forger of the adversary on the queries `dealerQuery`, then the
forgery test (`dealerMain_eq`).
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

section Left

variable (C) in
/-- Each adversary query becomes a dealer hybrid query through `DkgForger.toCeremony` and
`CeremonyAdversary.liftStreams`. -/
def dealerQuery (σ : Type) :
    QueryImpl ((unifSpec + HashSpec) + ((CeremonySpec C + (Tsig.OperatorSpec C + TopSessionSpec C)) +
        StateSpec σ))
      (OracleComp ((unifSpec + StreamWorld HashSpec C) + ((CeremonySpec C + SignSpec C) +
        StateSpec σ))) := fun t =>
  match t with
  | .inl (.inl n) => query (spec := (unifSpec + StreamWorld HashSpec C) + ((CeremonySpec C +
      SignSpec C) + StateSpec σ)) (.inl (.inl n))
  | .inl (.inr x) => query (spec := (unifSpec + StreamWorld HashSpec C) + ((CeremonySpec C +
      SignSpec C) + StateSpec σ)) (.inl (.inr (.inl x)))
  | .inr (.inl (.inl tree)) => query (spec := (unifSpec + StreamWorld HashSpec C) + ((CeremonySpec C +
      SignSpec C) + StateSpec σ)) (.inr (.inl (.inl tree)))
  | .inr (.inl (.inr (.inl r))) => query (spec := (unifSpec + StreamWorld HashSpec C) +
      ((CeremonySpec C + SignSpec C) + StateSpec σ)) (.inr (.inl (.inr (.request r))))
  | .inr (.inl (.inr (.inr r))) => query (spec := (unifSpec + StreamWorld HashSpec C) +
      ((CeremonySpec C + SignSpec C) + StateSpec σ)) (.inr (.inl (.inr (.top r))))
  | .inr (.inr t) => query (spec := (unifSpec + StreamWorld HashSpec C) + ((CeremonySpec C +
      SignSpec C) + StateSpec σ)) (.inr (.inr t))

/-- The forger of the adversary on `dealerQuery`, then the forgery test. -/
theorem dealerMain_eq (hash : Tsig.Hash C (OracleComp (unifSpec + HashSpec))) (D : Coalition C)
    (A : DkgForger HashSpec C E) :
    (A.toCeremony hash D).liftStreams.main =
      simulateQ (dealerQuery C A.net.State) A.main >>= fun forgery =>
        query (spec := (unifSpec + StreamWorld HashSpec C) + ((CeremonySpec C + SignSpec C) +
          StateSpec A.net.State)) (.inr (.inl (.inr (.test forgery)))) := by
  simp only [CeremonyAdversary.liftStreams, DkgForger.toCeremony]
  refine (simulateQ_bind _ _ _).trans (congrArg₂ (· >>= ·) ?_ ?_)
  · exact QueryImpl.simulateQ_simulateQ_eq_of_apply
      (fun t => by rcases t with (n | x) | ((tree | (r | r)) | t) <;> rfl) A.main
  · funext forgery
    rfl

end Left

section Right

variable (aes : Aes) (D : Coalition C) [Field E] [Algebra Bit E] (K : Constants C E)
  (circuits : RowCircuits) (settings : Settings) (ceremonies : ℕ)

omit [Field E] [Algebra Bit E] in
/-- A computation on the two copies of the stream world, inside the universal forger, on
`dealtSide` keeps the state of the forgery game and runs on the stream world. -/
private theorem run_simulateQ_dealtSide_roleLeft (top : GenTree) {α : Type} (y : OracleComp (RoleSpec C) α)
    (p : Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C)) :
    (simulateQ (dealtSide D top) (simulateQ (roleLeft (C := C)) y)).run p =
      (·, p) <$> simulateQ publicCopies y := by
  induction y using OracleComp.inductionOn generalizing p with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, roleLeft, StateT.run_bind, map_bind]
    change (StateT.lift (publicCopies t) >>= fun u =>
      simulateQ (dealtSide D top) (simulateQ (roleLeft (C := C)) (k u))).run p = _
    simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, ih]

/-- The simulated ceremony of the forger on the public roles, with the state of the forgery
game kept. -/
theorem run_flatForgerImpl_ceremony (top : GenTree) (data : Dealt C) (seeds : C.Term → Seed)
    (keys : C.Party → Option (Tsig.Keys C)) (A : DkgForger HashSpec C E) (tree : Tree)
    (s : CeremonyState C A.net.State Unit) (p : Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C)) :
    (flatForgerImpl aes D K circuits settings ceremonies top data seeds keys A
        (.inr (.inl (.inl tree)))).run (s, p) =
      (fun z => (z.1, (z.2, p))) <$> (forgerCeremonyWith circuits settings D ceremonies publicRoles
        ((byteWorld aes).emulatedHash D) (forgerParties (byteWorld aes) D K circuits settings data
          seeds keys) data (liftNet A.net) tree).run s := by
  simp only [flatForgerImpl, pairStateImpl, StateT.run_mk, univForgerImpl]
  erw [run_simulateQ_dealtSide_roleLeft, Functor.map_map, simulateQ_forgerCeremonyWith,
    univRoles_through_public]
  rfl

end Right

section Step

variable (aes : Aes) (D : Coalition C) [Field E] [Algebra Bit E] (K : Constants C E)
  (circuits : RowCircuits) (settings : Settings) (ceremonies : ℕ)

omit [Field E] [Algebra Bit E] in
/-- A delivered ceremony keeps the state of `Aux`. -/
theorem deliveredRequest_keeps_aux {α : Type}
    (hash : Hash C (OracleComp (unifSpec + StreamWorld HashSpec C)))
    (program : ℕ → Tree → OracleComp (unifSpec + StreamWorld HashSpec C)
      (C.Party → PartyM (StreamWorld HashSpec C) C E RealSpec GenTree))
    (A : NetAdversary (StreamWorld HashSpec C) C E) (tree : Tree) (s : CeremonyState C A.State α) :
    (fun x => (x, x.2.aux)) <$> (deliveredRequest publicRoles hash circuits settings D ceremonies
        program noBaseMonitor.tree A tree).run s =
      (fun x => (x, s.aux)) <$> (deliveredRequest publicRoles hash circuits settings D ceremonies
        program noBaseMonitor.tree A tree).run s := by
  simp only [deliveredRequest, ceremonyRequest, StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs <;> simp [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_modify,
    StateT.run_pure, map_bind]

variable {good : World HashSpec C → Prop}

/-- A delivered ceremony of the dealer has, with the state map `forgerStateOf` and any map `G`
of the state of `Aux`, the law of a ceremony of the flat handler of the forger, in each
world in which the two trees of the dealer are the settled tree `t`. -/
private theorem deliveredRequest_lawEq_flatCeremony {α τ : Type} (G : α → τ)
    (up : ∀ w w', good w → w ≤ w' → good w')
    (dealt seeds : C.Term → Seed) (keys held : C.Party → Option (Tsig.Keys C)) (data : Dealt C)
    (A : NetAdversary (StreamWorld HashSpec C) C E) (tree : Tree) (t : GenTree)
    (hdata : data.tree tree = some t)
    (settledProgram : ∀ w, good w → Settled w (dealerTree (hiddenHash (romHash C aes) D).toHash
      (gameParam D keys) dealt tree) t)
    (settledHeld : ∀ w, good w → Settled w (dealerTree (hiddenHash (romHash C aes) D).toHash
      (gameParam D held) (gameSeeds D held) tree) t)
    (hparam : ∀ i, (held i).map (·.publicParam) = (keys i).map (·.publicParam))
    (s : CeremonyState C A.State α) (hheld : s.held.keys = held) :
    LawEq good ((fun x => (x.1, (forgerStateOf keys x.2, G x.2.aux))) <$>
        (deliveredRequest publicRoles (hiddenHash (romHash C aes) D) circuits settings D ceremonies
          (dealerCeremonyParties (hiddenHash (romHash C aes) D) K circuits settings D dealt seeds keys)
          noBaseMonitor.tree A tree).run s)
      ((fun z => (z.1, (z.2, G s.aux))) <$> (forgerCeremonyWith circuits settings D ceremonies
          publicRoles ((byteWorld aes).emulatedHash D)
          (forgerParties (byteWorld aes) D K circuits settings data seeds keys) data A tree).run
        (forgerStateOf keys s)) := by
  have step := LawEq.map_left (deliveredRequest_lawEq_forgerCeremony circuits settings D ceremonies
    aes K up dealt seeds keys held data A tree t hdata settledProgram settledHeld hparam s hheld)
    (fun z => (z.1, (z.2, G s.aux)))
  refine (LawEq.of_eq ?_).trans step
  have keep := congrArg (fun y => (fun x => (x.1.1, (forgerStateOf keys x.1.2, G x.2))) <$> y)
    (deliveredRequest_keeps_aux D circuits settings ceremonies (hiddenHash (romHash C aes) D)
      (dealerCeremonyParties (hiddenHash (romHash C aes) D) K circuits settings D dealt seeds keys)
      A tree s)
  simp only [Functor.map_map] at keep
  rw [keep, Functor.map_map]

end Step

section General

variable {ι₀ ι₁ : Type} {spec₀ : OracleSpec ι₀} {spec₁ : OracleSpec ι₁} {σ : Type}
  {m : Type → Type} [Monad m] [LawfulMonad m]

/-- A run of a relabelled computation and a continuation is the run of the composed handler and
the run of the continuation. -/
private theorem run_simulateQ_simulateQ_bind (impl : QueryImpl spec₁ (StateT σ m))
    (so : QueryImpl spec₀ (OracleComp spec₁)) (composed : QueryImpl spec₀ (StateT σ m))
    (h : ∀ q, simulateQ impl (so q) = composed q) {α β : Type} (oa : OracleComp spec₀ α)
    (k : α → OracleComp spec₁ β) (s : σ) :
    (simulateQ impl (simulateQ so oa >>= k)).run s =
      (simulateQ composed oa).run s >>= fun z => (simulateQ impl (k z.1)).run z.2 := by
  rw [simulateQ_bind, StateT.run_bind, QueryImpl.simulateQ_simulateQ_eq_of_apply h]

end General

section Mains

variable (aes : Aes) (D : Coalition C) [Field E] [Algebra Bit E] (K : Constants C E)
  (circuits : RowCircuits) (settings : Settings) (ceremonies : ℕ)

/-- The ceremony adversary of the dealer hybrid on the oracle `Aux` of the guarded dealer. -/
abbrev dealerAdversary (A : DkgForger HashSpec C E) (top : GenTree) (init : DealerSide C) :
    CeremonyAdversary (StreamWorld HashSpec C) C E (dealerHybridAux aes D top init) :=
  ⟨(A.toCeremony (romHash C aes).toHash D).liftStreams.net,
    (A.toCeremony (romHash C aes).toHash D).liftStreams.main⟩

/-- The dealer hybrid handles each forger query by applying `deliveredImpl` to `dealerQuery`. -/
def dealerMainImpl (A : DkgForger HashSpec C E) (top : GenTree) (init : DealerSide C)
    (dealt seeds : C.Term → Seed) (keys : C.Party → Option (Tsig.Keys C)) :
    QueryImpl ((unifSpec + HashSpec) + ((CeremonySpec C + (Tsig.OperatorSpec C + TopSessionSpec C)) +
        StateSpec A.net.State))
      (StateT (CeremonyState C A.net.State (DealerSide C))
        (OracleComp (unifSpec + StreamWorld HashSpec C))) := fun q =>
  match q with
  | .inl (.inl n) => deliveredImpl publicRoles (hiddenHash (romHash C aes) D) circuits settings D ceremonies
      (dealerCeremonyParties (hiddenHash (romHash C aes) D) K circuits settings D dealt seeds keys)
      noBaseMonitor.tree (dealerAdversary aes D A top init) (.inl (.inl n))
  | .inl (.inr x) => deliveredImpl publicRoles (hiddenHash (romHash C aes) D) circuits settings D ceremonies
      (dealerCeremonyParties (hiddenHash (romHash C aes) D) K circuits settings D dealt seeds keys)
      noBaseMonitor.tree (dealerAdversary aes D A top init) (.inl (.inr (.inl x)))
  | .inr (.inl (.inl tree)) => deliveredImpl publicRoles (hiddenHash (romHash C aes) D) circuits settings D ceremonies
      (dealerCeremonyParties (hiddenHash (romHash C aes) D) K circuits settings D dealt seeds keys)
      noBaseMonitor.tree (dealerAdversary aes D A top init) (.inr (.inl (.inl tree)))
  | .inr (.inl (.inr (.inl r))) => deliveredImpl publicRoles (hiddenHash (romHash C aes) D) circuits settings D ceremonies
      (dealerCeremonyParties (hiddenHash (romHash C aes) D) K circuits settings D dealt seeds keys)
      noBaseMonitor.tree (dealerAdversary aes D A top init) (.inr (.inl (.inr (.request r))))
  | .inr (.inl (.inr (.inr r))) => deliveredImpl publicRoles (hiddenHash (romHash C aes) D) circuits settings D ceremonies
      (dealerCeremonyParties (hiddenHash (romHash C aes) D) K circuits settings D dealt seeds keys)
      noBaseMonitor.tree (dealerAdversary aes D A top init) (.inr (.inl (.inr (.top r))))
  | .inr (.inr t) => deliveredImpl publicRoles (hiddenHash (romHash C aes) D) circuits settings D ceremonies
      (dealerCeremonyParties (hiddenHash (romHash C aes) D) K circuits settings D dealt seeds keys)
      noBaseMonitor.tree (dealerAdversary aes D A top init) (.inr (.inr t))

/-- The main of the dealer hybrid is the forger of the adversary on `dealerMainImpl`, then the
forgery test. -/
theorem run_dealerMain (A : DkgForger HashSpec C E) (top : GenTree) (init : DealerSide C)
    (dealt seeds : C.Term → Seed) (keys : C.Party → Option (Tsig.Keys C))
    (s : CeremonyState C A.net.State (DealerSide C)) :
    (simulateQ (deliveredImpl publicRoles (hiddenHash (romHash C aes) D) circuits settings D ceremonies
      (dealerCeremonyParties (hiddenHash (romHash C aes) D) K circuits settings D dealt seeds keys)
      noBaseMonitor.tree (dealerAdversary aes D A top init))
        (dealerAdversary aes D A top init).main).run s =
      (simulateQ (dealerMainImpl aes D K circuits settings ceremonies A top init dealt seeds keys)
          A.main).run s >>= fun z =>
        (simulateQ (deliveredImpl publicRoles (hiddenHash (romHash C aes) D) circuits settings D ceremonies
      (dealerCeremonyParties (hiddenHash (romHash C aes) D) K circuits settings D dealt seeds keys)
      noBaseMonitor.tree (dealerAdversary aes D A top init))
          (query (spec := (unifSpec + StreamWorld HashSpec C) + ((CeremonySpec C +
            (dealerHybridAux aes D top init).spec) + StateSpec (dealerAdversary aes D A top init).net.State))
            (.inr (.inl (.inr (.test z.1)))))).run z.2 := by
  refine (congrArg (fun main => (simulateQ (deliveredImpl publicRoles (hiddenHash (romHash C aes) D)
      circuits settings D ceremonies
      (dealerCeremonyParties (hiddenHash (romHash C aes) D) K circuits settings D dealt seeds keys)
      noBaseMonitor.tree (dealerAdversary aes D A top init)) main).run s)
    (dealerMain_eq (romHash C aes).toHash D A)).trans ?_
  exact run_simulateQ_simulateQ_bind _ _ _
    (fun q => by rcases q with (n | x) | ((tree | (r | r)) | t) <;> exact simulateQ_spec_query _ _) _ _ s

/-- Under the ceremony tree agreement, the dealer and forger handlers give the same law to a
ceremony query after mapping their states. -/
private theorem dealerMainImpl_lawEq_flatForgerImpl_ceremony {good : World HashSpec C → Prop}
    (G : DealerSide C → Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C))
    (up : ∀ w w', good w → w ≤ w' → good w') (A : DkgForger HashSpec C E) (top : GenTree)
    (init : DealerSide C) (dealt seeds : C.Term → Seed) (keys held : C.Party → Option (Tsig.Keys C))
    (data : Dealt C) (tree : Tree) (t : GenTree) (hdata : data.tree tree = some t)
    (settledProgram : ∀ w, good w → Settled w (dealerTree (hiddenHash (romHash C aes) D).toHash
      (gameParam D keys) dealt tree) t)
    (settledHeld : ∀ w, good w → Settled w (dealerTree (hiddenHash (romHash C aes) D).toHash
      (gameParam D held) (gameSeeds D held) tree) t)
    (hparam : ∀ i, (held i).map (·.publicParam) = (keys i).map (·.publicParam))
    (s : CeremonyState C A.net.State (DealerSide C)) (hheld : s.held.keys = held) :
    LawEq good ((fun x => (x.1, (forgerStateOf keys x.2, G x.2.aux))) <$>
        (dealerMainImpl aes D K circuits settings ceremonies A top init dealt seeds keys
          (.inr (.inl (.inl tree)))).run s)
      ((flatForgerImpl aes D K circuits settings ceremonies top data seeds keys A
        (.inr (.inl (.inl tree)))).run (forgerStateOf keys s, G s.aux)) := by
  rw [run_flatForgerImpl_ceremony]
  have left : (dealerMainImpl aes D K circuits settings ceremonies A top init dealt seeds keys
      (.inr (.inl (.inl tree)))).run s =
      (deliveredRequest publicRoles (hiddenHash (romHash C aes) D) circuits settings D ceremonies
        (dealerCeremonyParties (hiddenHash (romHash C aes) D) K circuits settings D dealt seeds keys)
        noBaseMonitor.tree (liftNet A.net) tree).run s := by
    rfl
  rw [left]
  exact deliveredRequest_lawEq_flatCeremony aes D K circuits settings ceremonies G up dealt seeds keys
    held data (liftNet A.net) tree t hdata settledProgram settledHeld hparam s hheld

end Mains

section Flat

variable (aes : Aes) (D : Coalition C) [Field E] [Algebra Bit E] (K : Constants C E)
  (circuits : RowCircuits) (settings : Settings) (ceremonies : ℕ)

/-- **State map for the dealer and forger runs**. Use `forgerStateOf` for the forger and `G` on
the auxiliary state for the forgery game. -/
def flatStateOf {σ : Type} (keys : C.Party → Option (Tsig.Keys C))
    (G : DealerSide C → Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C))
    (s : CeremonyState C σ (DealerSide C)) :
    CeremonyState C σ Unit × (Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C)) :=
  (forgerStateOf keys s, G s.aux)

/-- The forger's other queries draw coins, call the hash or access its state. -/
private def IsPlainQuery {σ : Type} :
    ((unifSpec + HashSpec) + ((CeremonySpec C + (Tsig.OperatorSpec C + TopSessionSpec C)) +
      StateSpec σ)).Domain → Prop
  | .inl _ => True
  | .inr (.inr _) => True
  | _ => False

/-- A coin, a hash call or a state cell of the forger has one answer on the two handlers, with
the state map `flatStateOf`. -/
private theorem dealerMainImpl_flat_plain (A : DkgForger HashSpec C E) (top : GenTree) (init : DealerSide C)
    (dealt seeds : C.Term → Seed) (keys : C.Party → Option (Tsig.Keys C)) (data : Dealt C)
    (G : DealerSide C → Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C))
    (q : ((unifSpec + HashSpec) + ((CeremonySpec C + (Tsig.OperatorSpec C + TopSessionSpec C)) +
      StateSpec A.net.State)).Domain) (hq : IsPlainQuery q)
    (s : CeremonyState C A.net.State (DealerSide C)) :
    (fun p => (p.1, flatStateOf keys G p.2)) <$>
        (dealerMainImpl aes D K circuits settings ceremonies A top init dealt seeds keys q).run s =
      (flatForgerImpl aes D K circuits settings ceremonies top data seeds keys A q).run
        (flatStateOf keys G s) := by
  rcases q with (n | x) | ((tree | (r | r)) | (_ | state))
  · have hl : (dealerMainImpl aes D K circuits settings ceremonies A top init dealt seeds keys
        (.inl (.inl n))).run s =
        (fun a => (a, s)) <$> (liftM ((unifSpec + StreamWorld HashSpec C).query (.inl n)) :
          OracleComp (unifSpec + StreamWorld HashSpec C) _) := rfl
    have hr : (flatForgerImpl aes D K circuits settings ceremonies top data seeds keys A
        (.inl (.inl n))).run (flatStateOf keys G s) =
        (fun a => (a, flatStateOf keys G s)) <$> (liftM ((unifSpec + StreamWorld HashSpec C).query
          (.inl n)) : OracleComp (unifSpec + StreamWorld HashSpec C) _) := by
      simp only [flatForgerImpl, pairStateImpl, StateT.run_mk, univForgerImpl, StateT.run_lift,
        simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure,
        dealtSide, streamSideImpl, publicCopies, QueryImpl.add_apply_inl, QueryImpl.ofLift_apply,
        bind_assoc, pure_bind, map_bind, map_pure]
      rw [map_eq_bind_pure_comp]
      rfl
    rw [hl, hr, Functor.map_map]
  · have hl : (dealerMainImpl aes D K circuits settings ceremonies A top init dealt seeds keys
        (.inl (.inr x))).run s =
        (fun a => (a, s)) <$> (liftM ((unifSpec + StreamWorld HashSpec C).query (.inr (.inl x))) :
          OracleComp (unifSpec + StreamWorld HashSpec C) _) := rfl
    have hr : (flatForgerImpl aes D K circuits settings ceremonies top data seeds keys A
        (.inl (.inr x))).run (flatStateOf keys G s) =
        (fun a => (a, flatStateOf keys G s)) <$> (liftM ((unifSpec + StreamWorld HashSpec C).query
          (.inr (.inl x))) : OracleComp (unifSpec + StreamWorld HashSpec C) _) := by
      simp only [flatForgerImpl, pairStateImpl, StateT.run_mk, univForgerImpl, StateT.run_lift,
        simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure,
        dealtSide, streamSideImpl, publicCopies, QueryImpl.add_apply_inl, QueryImpl.ofLift_apply, bind_assoc, pure_bind, map_bind, map_pure, ]
      rw [map_eq_bind_pure_comp]
      rfl
    rw [hl, hr, Functor.map_map]
  · exact absurd hq id
  · exact absurd hq id
  · exact absurd hq id
  · have hl : (dealerMainImpl aes D K circuits settings ceremonies A top init dealt seeds keys
        (.inr (.inr .read))).run s = pure (s.adversary, s) := rfl
    have hr : (flatForgerImpl aes D K circuits settings ceremonies top data seeds keys A
        (.inr (.inr .read))).run (flatStateOf keys G s) =
        pure (s.adversary, flatStateOf keys G s) := by
      simp only [flatForgerImpl, pairStateImpl, StateT.run_mk, univForgerImpl, dealtSide, publicCopies, ]
      rfl
    rw [hl, hr]
    exact map_pure _ _
  · have hl : (dealerMainImpl aes D K circuits settings ceremonies A top init dealt seeds keys
        (.inr (.inr (.write state)))).run s = pure ((), { s with adversary := state }) := rfl
    have hr : (flatForgerImpl aes D K circuits settings ceremonies top data seeds keys A
        (.inr (.inr (.write state)))).run (flatStateOf keys G s) =
        pure ((), flatStateOf keys G { s with adversary := state }) := by
      simp only [flatForgerImpl, pairStateImpl, StateT.run_mk, univForgerImpl, dealtSide, publicCopies, ]
      rfl
    rw [hl, hr]
    exact map_pure _ _

/-- If dealer queries preserve the invariant, requests agree in law and the ceremony trees are
settled, the mapped dealer run has the law of the forger's run. -/
theorem simulateQ_dealerMainImpl_lawEq_flat (A : DkgForger HashSpec C E) (top : GenTree)
    (init : DealerSide C) (dealt seeds : C.Term → Seed) (keys held : C.Party → Option (Tsig.Keys C))
    (data : Dealt C) (G : DealerSide C → Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C))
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
    (request : ∀ (r : Tsig.Request C) s, LawEq (good s)
      ((fun p => (p.1, flatStateOf keys G p.2)) <$>
        (dealerMainImpl aes D K circuits settings ceremonies A top init dealt seeds keys
          (.inr (.inl (.inr (.inl r))))).run s)
      ((flatForgerImpl aes D K circuits settings ceremonies top data seeds keys A
        (.inr (.inl (.inr (.inl r))))).run (flatStateOf keys G s)))
    (topRequest : ∀ (r : TopRequest C) s, LawEq (good s)
      ((fun p => (p.1, flatStateOf keys G p.2)) <$>
        (dealerMainImpl aes D K circuits settings ceremonies A top init dealt seeds keys
          (.inr (.inl (.inr (.inr r))))).run s)
      ((flatForgerImpl aes D K circuits settings ceremonies top data seeds keys A
        (.inr (.inl (.inr (.inr r))))).run (flatStateOf keys G s)))
    (keep : ∀ q s w, good s w → ∀ p ∈ support ((simulateQ worldImpl
      ((dealerMainImpl aes D K circuits settings ceremonies A top init dealt seeds keys q).run s)).run
        w), good p.1.2 p.2)
    {α : Type} (oa : OracleComp ((unifSpec + HashSpec) +
      ((CeremonySpec C + (Tsig.OperatorSpec C + TopSessionSpec C)) + StateSpec A.net.State)) α)
    (s : CeremonyState C A.net.State (DealerSide C)) :
    LawEq (good s) ((fun p => (p.1, flatStateOf keys G p.2)) <$>
        (simulateQ (dealerMainImpl aes D K circuits settings ceremonies A top init dealt seeds keys)
          oa).run s)
      ((simulateQ (flatForgerImpl aes D K circuits settings ceremonies top data seeds keys A) oa).run
        (flatStateOf keys G s)) := by
  refine simulateQ_lawEq_map good (flatStateOf keys G) _ _ (fun q s => ?_) keep oa s
  rcases q with (n | x) | ((tree | (r | r)) | (_ | state))
  · exact LawEq.of_eq (dealerMainImpl_flat_plain aes D K circuits settings ceremonies A top init dealt
      seeds keys data G (.inl (.inl n)) trivial s)
  · exact LawEq.of_eq (dealerMainImpl_flat_plain aes D K circuits settings ceremonies A top init dealt
      seeds keys data G (.inl (.inr x)) trivial s)
  · intro β k w q hw
    exact dealerMainImpl_lawEq_flatForgerImpl_ceremony aes D K circuits settings ceremonies G
      (fun w w' h hle => up s w w' h hle) A top init dealt seeds keys held data tree (reference tree)
      (hdata tree) (fun w hw => settledProgram s w tree hw) (fun w hw => settledHeld s w tree hw)
      hparam s (hheld s w hw) β k w q hw
  · exact request r s
  · exact topRequest r s
  · exact LawEq.of_eq (dealerMainImpl_flat_plain aes D K circuits settings ceremonies A top init dealt
      seeds keys data G (.inr (.inr .read)) trivial s)
  · exact LawEq.of_eq (dealerMainImpl_flat_plain aes D K circuits settings ceremonies A top init dealt
      seeds keys data G (.inr (.inr (.write state))) trivial s)

end Flat

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing
