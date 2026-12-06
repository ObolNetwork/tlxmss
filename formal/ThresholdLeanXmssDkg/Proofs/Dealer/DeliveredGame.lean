module

public import ThresholdLeanXmssDkg.Proofs.Dealer.DeliveredCeremony

/-!
# The forgery game with the dealt dealer in the stream world

The monad of the forgery game is a state monad with the log in the state (`run_writerStateImpl`).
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

section Writer

variable {κ ι : Type} {X : OracleSpec κ} {hs : OracleSpec ι}

/-- A state handler appends the log of each call to the accumulated forgery game log. -/
def writerStateImpl (impl : QueryImpl X (GameM hs C)) :
    QueryImpl X (StateT (Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C))
      (OracleComp (unifSpec + hs))) := fun x =>
  StateT.mk fun p => (fun z => (z.1.1, (z.1.2, p.2 ++ z.2))) <$> ((impl x).run p.1).run

/-- A computation on a handler in the monad of the forgery game is the computation on the
handler with the log in the state. -/
theorem run_writerStateImpl (impl : QueryImpl X (GameM hs C)) {α : Type} (oa : OracleComp X α)
    (st : Tsig.SignerState C) (log : QueryLog (Tsig.OperatorSpec C)) :
    (fun z => (z.1.1, (z.1.2, log ++ z.2))) <$> ((simulateQ impl oa).run st).run =
      (simulateQ (writerStateImpl impl) oa).run (st, log) := by
  induction oa using OracleComp.inductionOn generalizing st log with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, WriterT.run_bind', map_bind,
      writerStateImpl, StateT.run_mk, bind_map_left]
    refine bind_congr fun z => ?_
    rw [← ih]
    simp [Functor.map_map, List.append_assoc]

end Writer

section Universal

variable (C) in
/-- The universal forger can call both copies of the stream world and request operators in the
forgery game and the top sessions. -/
abbrev UnivSpec := RoleSpec C + (Tsig.OperatorSpec C + TopSessionSpec C)

/-- The two copies of the stream world inside the oracles of the universal forger. -/
def roleLeft : QueryImpl (RoleSpec C) (OracleComp (UnivSpec C)) := fun t =>
  liftM ((UnivSpec C).query (.inl t))

/-- The byte world logs adversary calls and omits calls of the emulated honest operators from
the log. -/
def byteRoles (aes : Aes) : QueryImpl (RoleSpec C) (SetupM C) :=
  (byteWorld (C := C) aes).streamCall true + (byteWorld (C := C) aes).streamCall false

/-- `forgerSignRequest` on the oracles of the universal forger. -/
def signUniv (D : Coalition C) {σ : Type} (data : Dealt C) (s : CeremonyState C σ Unit) :
    (request : Tsig.Request C) → OracleComp (UnivSpec C) (Tsig.OperatorSpec C request)
  | .corrupt _ => pure none
  | .tree b =>
      if (heldParam D s.held.public).isSome ∧ (heldTree D s.held.public .top).isSome ∧
        (heldTree D s.held.public (.bottom b)).isSome then pure (data.bottom b) else pure none
  | .round1 i J leafIndex message =>
      if (s.held.public.publicParam i).isSome then
        liftM ((UnivSpec C).query (.inr (.inl (.round1 i J leafIndex message))))
      else pure none
  | .round2 i J leafIndex message parts =>
      if (s.held.public.publicParam i).isSome ∧ (heldParam D s.held.public).isSome ∧
        (heldTree D s.held.public .top).isSome ∧
        (heldTree D s.held.public (.bottom (Tsig.treeOf leafIndex))).isSome then
        liftM ((UnivSpec C).query (.inr (.inl (.round2 i J leafIndex message parts))))
      else pure none

/-- `forgerTopRequest` on the oracles of the universal forger. -/
def topUniv (D : Coalition C) {σ : Type} (s : CeremonyState C σ Unit) :
    (request : TopRequest C) → OracleComp (UnivSpec C) (TopSessionSpec C request)
  | .round1 i J b =>
      if (s.held.public.publicParam i).isSome ∧ (heldParam D s.held.public).isSome ∧
        (heldTree D s.held.public .top).isSome ∧ (heldTree D s.held.public (.bottom b)).isSome then
        liftM ((UnivSpec C).query (.inr (.inr (.round1 i J b))))
      else pure none
  | .round2 i J b parts =>
      if (s.held.public.publicParam i).isSome ∧ (heldParam D s.held.public).isSome ∧
        (heldTree D s.held.public .top).isSome ∧ (heldTree D s.held.public (.bottom b)).isSome then
        liftM ((UnivSpec C).query (.inr (.inr (.round2 i J b parts))))
      else pure none

variable (aes : Aes) (D : Coalition C) [Field E] [Algebra Bit E] (K : Constants C E)
  (circuits : RowCircuits) (settings : Settings) (ceremonies : ℕ)

/-- **Universal forger handler**. It routes adversary calls to the first stream oracle, runs
simulated ceremonies with the universal roles and sends operator requests to the operators. -/
def univForgerImpl (data : Dealt C) (seeds : C.Term → Seed) (keys : C.Party → Option (Tsig.Keys C))
    (A : DkgForger HashSpec C E) :
    QueryImpl ((unifSpec + HashSpec) + ((CeremonySpec C + (Tsig.OperatorSpec C + TopSessionSpec C)) +
        StateSpec A.net.State))
      (StateT (CeremonyState C A.net.State Unit) (OracleComp (UnivSpec C))) := fun t =>
  match t with
  | .inl (.inl n) => StateT.lift (liftM ((UnivSpec C).query (.inl (.inl (.inl n)))))
  | .inl (.inr x) => StateT.lift (liftM ((UnivSpec C).query (.inl (.inl (.inr (.inl x))))))
  | .inr (.inl (.inl tree)) => StateT.mk fun s =>
      simulateQ roleLeft ((forgerCeremonyWith circuits settings D ceremonies (univRoles C)
        ((byteWorld aes).emulatedHash D)
        (forgerParties (byteWorld aes) D K circuits settings data seeds keys) data (liftNet A.net)
        tree).run s)
  | .inr (.inl (.inr (.inl request))) => do
      let s ← get
      StateT.lift (signUniv D data s request)
  | .inr (.inl (.inr (.inr request))) => do
      let s ← get
      StateT.lift (topUniv D s request)
  | .inr (.inr .read) => (·.adversary) <$> get
  | .inr (.inr (.write state)) => modify fun s => { s with adversary := state }

/-- `liftTable` of `liftSetup` sends each call of the emulated setup to the coins and the byte
oracle. -/
theorem run_liftTable_liftSetup {α : Type} (x : SetupM C α) (table : TableState C) :
    (liftTable (liftSetup x)).run table = simulateQ (setupLeft (X := Tsig.OperatorSpec C +
      TopSessionSpec C)) (x.run table) := by
  change simulateQ toTopForger (simulateQ toForger (x.run table)) = _
  exact QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => by
    simp only [toForger, setupLeft]
    rw [simulateQ_spec_query]
    rfl) _

omit [Field E] [Algebra Bit E] in
/-- A computation on the two copies of the stream world, inside the universal forger, is the
computation on the two calls of the world of the forger on bytes. -/
private theorem run_simulateQ_byteSide_roleLeft {α : Type} (y : OracleComp (RoleSpec C) α)
    (table : TableState C) :
    (simulateQ (byteSideImpl (byteRoles aes)) (simulateQ roleLeft y)).run table =
      simulateQ (setupLeft (X := Tsig.OperatorSpec C + TopSessionSpec C))
        ((simulateQ (byteRoles aes) y).run table) := by
  rw [QueryImpl.simulateQ_mapStateTBase_run]
  congr 1
  exact QueryImpl.simulateQ_simulateQ_eq_of_apply (fun g => by
    simp only [roleLeft]
    rw [simulateQ_spec_query]
    rfl) y

omit [Field E] [Algebra Bit E] in
private theorem simulateQ_byteSide_signUniv {σ : Type} (data : Dealt C) (s : CeremonyState C σ Unit)
    (request : Tsig.Request C) :
    simulateQ (byteSideImpl (byteRoles aes)) (signUniv D data s request) =
      liftTable (forgerSignRequest D data s request) := by
  ext table
  cases request <;> simp only [signUniv, forgerSignRequest] <;> (try split_ifs) <;>
    simp [liftTable, operatorCall, byteSideImpl, toTopForger] <;> rfl

omit [Field E] [Algebra Bit E] in
private theorem simulateQ_byteSide_topUniv {σ : Type} (s : CeremonyState C σ Unit) (request : TopRequest C) :
    simulateQ (byteSideImpl (byteRoles aes)) (topUniv D s request) = forgerTopRequest D s request := by
  ext table
  cases request <;> simp only [topUniv, forgerTopRequest] <;> split_ifs <;>
    rfl

/-- The universal handler, with the two copies of the stream world in the world of the forger
on bytes, is `forgerTopImpl`. -/
private theorem simulateQ_univForgerImpl (data : Dealt C) (seeds : C.Term → Seed)
    (keys : C.Party → Option (Tsig.Keys C)) (A : DkgForger HashSpec C E) (t) (s) :
    simulateQ (byteSideImpl (byteRoles aes))
        ((univForgerImpl aes D K circuits settings ceremonies data seeds keys A t).run s) =
      ((forgerTopImpl (byteWorld aes) D K circuits settings ceremonies data seeds keys A) t).run
        s := by
  ext table
  rcases t with (n | x) | ((tree | request | request) | (_ | state))
  · simp [univForgerImpl, forgerTopImpl, byteSideImpl, byteRoles, run_liftTable_liftSetup,
      ForgerWorld.streamCall]
  · simp [univForgerImpl, forgerTopImpl, byteSideImpl, byteRoles, run_liftTable_liftSetup,
      ForgerWorld.streamCall]
  · simp only [univForgerImpl, forgerTopImpl, StateT.run_mk]
    refine (run_simulateQ_byteSide_roleLeft aes _ table).trans ?_
    refine Eq.trans ?_ (run_liftTable_liftSetup _ table).symm
    congr 1
    refine congrArg (fun z => StateT.run z table) ((simulateQ_forgerCeremonyWith circuits settings D ceremonies (byteRoles aes) (univRoles C)
      ((byteWorld aes).emulatedHash D) (forgerParties (byteWorld aes) D K circuits settings data seeds
        keys) data (liftNet A.net) tree s).trans ?_)
    rw [byteRoles, univRoles_through_roles]
    rfl
  · simp [univForgerImpl, forgerTopImpl]
    rw [simulateQ_byteSide_signUniv]
  · simp [univForgerImpl, forgerTopImpl]
    rw [simulateQ_byteSide_topUniv]
  · simp only [univForgerImpl, forgerTopImpl]
    rfl
  · simp only [univForgerImpl, forgerTopImpl]
    rfl

omit [Field E] [Algebra Bit E] in
private theorem liftTable_bind {α β : Type} (x : TableM C α) (f : α → TableM C β) :
    liftTable (x >>= f) = liftTable x >>= fun a => liftTable (f a) := by
  ext table
  simp [liftTable, StateT.run_bind, simulateQ_bind]

/-- The tree requests of `treePhase` on the oracles of the universal forger. -/
def treeUniv : OracleComp (UnivSpec C) (Fin (2 ^ LAYER_HEIGHT) → Option (Tsig.BottomTree × Digest)) := do
  let trees ← (List.finRange (2 ^ LAYER_HEIGHT)).mapM fun b =>
    (liftM ((UnivSpec C).query (.inr (.inl (.tree b)))) :
      OracleComp (UnivSpec C) (Option (Tsig.BottomTree × Digest)))
  pure fun b => trees.getD b.val none

omit [Field E] [Algebra Bit E] in
private theorem simulateQ_byteSide_treeUniv :
    simulateQ (byteSideImpl (byteRoles aes)) (treeUniv (C := C)) = liftTable (treePhase (C := C)) := by
  have hcall : ∀ b : Fin (2 ^ LAYER_HEIGHT),
      simulateQ (byteSideImpl (byteRoles aes))
        (liftM ((UnivSpec C).query (.inr (.inl (.tree b)))) :
          OracleComp (UnivSpec C) (Option (Tsig.BottomTree × Digest))) =
      liftTable (operatorCall (.tree b) : TableM C (Option (Tsig.BottomTree × Digest))) := by
    intro b
    ext table
    simp [liftTable, operatorCall, toTopForger]
    rfl
  have hpure : ∀ {α : Type} (a : α), liftTable (pure a : TableM C α) = pure a := fun a => by
    ext table
    rfl
  have hmap : ∀ {β : Type} (f : Fin (2 ^ LAYER_HEIGHT) → TableM C β)
      (g : Fin (2 ^ LAYER_HEIGHT) → OracleComp (UnivSpec C) β),
      (∀ b, simulateQ (byteSideImpl (byteRoles aes)) (g b) = liftTable (f b)) →
      ∀ l : List (Fin (2 ^ LAYER_HEIGHT)),
        simulateQ (byteSideImpl (byteRoles aes)) (l.mapM g) = liftTable (l.mapM f) := by
    intro β f g hfg l
    induction l with
    | nil => exact (hpure []).symm
    | cons b l ih =>
      simp only [List.mapM_cons, simulateQ_bind, simulateQ_pure, hfg, ih, liftTable_bind, hpure]
  unfold treeUniv treePhase
  rw [simulateQ_bind, hmap _ _ hcall, liftTable_bind]
  congr 1

variable (C) in
/-- The universal forger requests the trees and then runs the adversary's forger on the
universal handler. -/
def univForger (A : DkgForger HashSpec C E) (state : A.net.State)
    (keys : C.Party → Option (Tsig.Keys C)) (ok : Bool) (pub : TopPublic C) :
    OracleComp (UnivSpec C) Tsig.Forgery := do
  let bottom ← treeUniv
  let held := committed ok keys
  let data : Dealt C := ⟨pub.coalition, bottom, pub.top, fun _ => ⟨0, 0⟩⟩
  (simulateQ (univForgerImpl aes D K circuits settings ceremonies data (gameSeeds D held) held A)
    A.main).run' (ceremonySeedState D state keys ok ())

/-- `dealtForger` is the universal forger with the two copies of the stream world in the world of
the forger on bytes, from the table `table`. -/
theorem dealtForger_main (A : DkgForger HashSpec C E) (state : A.net.State)
    (keys : C.Party → Option (Tsig.Keys C)) (ok : Bool) (table : TableState C) (pub : TopPublic C) :
    (dealtForger aes K circuits settings ceremonies D A state keys ok table).main pub =
      (simulateQ (byteSideImpl (byteRoles aes))
        (univForger C aes D K circuits settings ceremonies A state keys ok pub)).run' table := by
  simp only [dealtForger, univForger, simulateQ_bind, simulateQ_byteSide_treeUniv]
  congr 2
  funext bottom
  simp only [StateT.run'_eq, simulateQ_map]
  rw [simulateQ_StateT_compose _ _ _
    (simulateQ_univForgerImpl aes D K circuits settings ceremonies _ _ _ A)]

end Universal

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing
