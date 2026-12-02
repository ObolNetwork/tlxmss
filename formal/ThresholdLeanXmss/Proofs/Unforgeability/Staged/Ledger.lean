module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.EndpointClassifyRun

/-!
# Proofs: the binding ledger of the eager signer

The instrumented signer writes one entry at each new binding of a leaf index.
The entry has the request, the selected signature and the oracle caches before and after the search.
Without its ledger, the instrumented run is the prepared run.
-/

@[expose] public section

open OracleComp OracleSpec

namespace LeanXmssStaged.CappedChain

open XmssSecurity (Concrete.materializePrecomputation Concrete.precomputedSignWithEncoding
    HashSpec LeafIndex Message OracleWorld SecretKey SigningCacheEntry SigningCacheTrace romImpl)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-! ## The ledger -/

/-- The entry of a new binding, with the raw result of its search and the caches around it. -/
def searchedEntry (v : View) (e : Xmss.LeafIndex) (m : Xmss.Message)
    (found : Option Found) (pre post : QueryCache HashSpec) : SigningCacheEntry :=
  ⟨⟨toLeafIndex e, toMessage m⟩, found.map (fun f =>
    Concrete.precomputedSignWithEncoding
      (Concrete.materializePrecomputation v.cache v.secretKey)
      (toLeafIndex e) (toRandomness f.1) (fun i => f.2[i.val])), pre, post⟩

/-- The ledger of a prefix has one entry for each leaf index and caches below its cache.
Each returned signature has an entry with that signature. -/
def ledgerPrefix (log : SLog) (bs : SigningCacheTrace)
    (c : QueryCache HashSpec) : Prop :=
  (bs.map (fun t => t.request.leafIndex)).Nodup ∧ bs.CachesLe c ∧
    ∀ e m t, (⟨.sign e m, some (.signature t)⟩ :
        (_ : RequestA) × Option AnswerA) ∈ log →
      ∃ b ∈ bs, b.request = ⟨toLeafIndex e, toMessage m⟩ ∧
        b.signature = some (toSignature t)

/-- The selected randomness of the next entry has the law of a search from a fresh uniform base.
The search starts at the cache before it. -/
def selectionLaw (sk : SecretKey) (e : LeafIndex) (m : Message)
    (pre : QueryCache HashSpec) (nextEntry : ProbComp SigningCacheEntry) : Prop :=
  (fun t => t.signature.map (·.randomness)) <$> nextEntry =ᵈ
    (fun z => z.1.result.map (·.randomness)) <$>
      (simulateQ romImpl (bindLeaf sk e m)).run pre

/-! ## The instrumented signer -/

/-- The leaf index and the message of a request that binds a new leaf index. -/
def newBinding (st : StateE) : RequestA → Option (Xmss.LeafIndex × Xmss.Message)
  | .opening e m | .sign e m => if (st.bound e).isNone then some (e, m) else none
  | _ => none

/-- The rest of an `opening` or a `sign` after its binding. -/
noncomputable def afterBinding (st : StateE) :
    RequestA → StateE → OracleComp OracleWorld (Option AnswerA × StateE)
  | .opening e _, next => pure (some (.opening e (st.key.seed .bottom e)), next)
  | .sign e _, next => (fun r : Except Xmss.XmssError Xmss.Signature × Xmss.SecretKey =>
      (r.1.toOption.map AnswerA.signature, ({ next with secretKey := r.2 } : StateE))) <$>
      (liftM (signFrom Xmss.Unforgeability.H next.toStateA e (next.found e)) :
        OracleComp OracleWorld (Except Xmss.XmssError Xmss.Signature × Xmss.SecretKey))
  | _, next => pure (none, next)

/-- A request of the eager signer at a new binding is the binding, then the rest. -/
theorem schemeEager_sign_of_newBinding {st : StateE} {q : RequestA} {e : Xmss.LeafIndex}
    {m : Xmss.Message} (h : newBinding st q = some (e, m)) :
    schemeEager.sign st q =
      (liftM (st.bindWith (search Xmss.Unforgeability.H) e m) : OracleComp OracleWorld StateE) >>=
        afterBinding st q := by
  cases q with
  | opening e' m' =>
      simp only [newBinding] at h
      split at h
      · rename_i hnone
        cases h
        have hr : st.refuses e m = false := by
          simp [StateA.refuses, Option.isNone_iff_eq_none.mp hnone]
        rw [schemeEager_sign_opening st e m hr, map_eq_bind_pure_comp]
        rfl
      · cases h
  | sign e' m' =>
      simp only [newBinding] at h
      split at h
      · rename_i hnone
        cases h
        have hr : st.refuses e m = false := by
          simp [StateA.refuses, Option.isNone_iff_eq_none.mp hnone]
        rw [schemeEager_sign_sign st e m hr]
        rfl
      · cases h
  | tree b => cases h
  | find e' m' => cases h

/-- One request of the instrumented signer. A new binding writes its entry, with the cache
before and after its search. -/
noncomputable def ledgerRequest (v : View) (st : StateE) (q : RequestA) :
    StateT (QueryCache HashSpec) ProbComp ((Option AnswerA × StateE) × SigningCacheTrace) :=
  match newBinding st q with
  | some (e, m) => do
      let pre ← get
      let next ← simulateQ HashSpec.romImpl
        (liftM (st.bindWith (search Xmss.Unforgeability.H) e m) : OracleComp OracleWorld StateE)
      let post ← get
      let reply ← simulateQ HashSpec.romImpl (afterBinding st q next)
      pure (reply, [searchedEntry v e m (next.found e) pre post])
  | none => (fun reply => (reply, [])) <$> simulateQ HashSpec.romImpl (schemeEager.sign st q)

/-- Without its entries, a request of the instrumented signer is a request of the eager
signer. -/
theorem ledgerRequest_erase (v : View) (st : StateE) (q : RequestA) (c : QueryCache HashSpec) :
    (fun x => (x.1.1, x.2)) <$> (ledgerRequest v st q).run c =
      (simulateQ HashSpec.romImpl (schemeEager.sign st q)).run c := by
  unfold ledgerRequest
  split
  · rename_i e m h
    rw [schemeEager_sign_of_newBinding h]
    simp [StateT.run_bind, StateT.run_get, map_bind, simulateQ_bind]
  · simp [StateT.run_map, Functor.map_map]

/-- The state of the instrumented signer: the state of the eager signer, the log and the ledger. -/
abbrev LedgerState := StateE × SLog × SigningCacheTrace

/-- The oracles of the adversary with the instrumented signer, on the random oracle. -/
noncomputable def ledgerImpl (v : View) :
    QueryImpl (OracleWorld + SufCma.SigningSpec RequestA AnswerA)
      (StateT LedgerState (StateT (QueryCache HashSpec) ProbComp))
  | .inl t => StateT.lift (HashSpec.romImpl t)
  | .inr q => StateT.mk fun s =>
      (fun x => (x.1.1, (x.1.2, s.2.1 ++ [⟨q, x.1.1⟩], s.2.2 ++ x.2))) <$> ledgerRequest v s.1 q

/-- Without its ledger, a run of the instrumented signer is a run of the eager signer. -/
theorem ledgerRun_erase (v : View) {α : Type}
    (oa : OracleComp (OracleWorld + SufCma.SigningSpec RequestA AnswerA) α)
    (s : LedgerState) (c : QueryCache HashSpec) :
    (fun z => (((z.1.1, z.1.2.1), z.1.2.2.1), z.2)) <$>
        ((simulateQ (ledgerImpl v) oa).run s).run c =
      (fun z => (((z.1.1.1, z.1.1.2), s.2.1 ++ z.1.2), z.2)) <$>
        (simulateQ HashSpec.romImpl ((simulateQ signerImpl oa).run s.1).run).run c := by
  induction oa using OracleComp.inductionOn generalizing s c with
  | pure x => simp
  | query_bind t k ih =>
      rcases t with t | q
      · simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, WriterT.run_bind',
          map_bind, ledgerImpl, signerImpl, QueryImpl.add_apply_inl, StateT.run_lift, bind_assoc,
          pure_bind, ih]
        have hlift : ((QueryImpl.ofLift OracleWorld
            (StateT StateE (WriterT SLog (OracleComp OracleWorld))) t).run s.1).run =
            (fun a => ((a, s.1), ([] : SLog))) <$>
              (liftM (OracleSpec.query t) : OracleComp OracleWorld _) := by
          change ((StateT.lift (monadLift (liftM (OracleSpec.query t) : OracleComp OracleWorld _)) :
            StateT StateE (WriterT SLog (OracleComp OracleWorld)) _).run s.1).run = _
          simp
        rw [hlift]
        simp [bind_map_left]
      · simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, WriterT.run_bind',
          map_bind, ledgerImpl, signerImpl, QueryImpl.add_apply_inr, SufCma.signingOracle,
          StateT.run_mk, WriterT.run_mk, ih, bind_map_left]
        rw [← ledgerRequest_erase v s.1 q c, bind_map_left]
        simp only [simulateQ_map, StateT.run_map, Functor.map_map]
        refine bind_congr fun a => ?_
        congr 1
        funext z
        simp [List.append_assoc]

/-- The prepared run with the instrumented signer. It also returns the ledger of the run. -/
noncomputable def ledgerPreparedRun {α β : Type} (j : StartLaw)
    (main : PublicKeyA → OracleComp (OracleWorld + SufCma.SigningSpec RequestA AnswerA) α)
    (post : PublicKeyA → α × SLog → OracleComp OracleWorld β) :
    ProbComp (((((PublicKeyA × StateE) × (α × SLog) × β) × QueryCache HashSpec) × View) ×
      SigningCacheTrace) := do
  let (x, v) ← j
  let ((y, s), c) ← ((simulateQ (ledgerImpl v) (main x.1.1)).run (x.1.2, [], [])).run x.2
  let (b, c') ← (simulateQ HashSpec.romImpl (post x.1.1 (y, s.2.1))).run c
  pure ((((x.1, (y, s.2.1), b), c'), v), s.2.2)

/-- Without its ledger, the instrumented prepared run is the prepared run, with its log, its
final cache and its view. -/
theorem ledgerPreparedRun_erase {α β : Type} (j : StartLaw)
    (main : PublicKeyA → OracleComp (OracleWorld + SufCma.SigningSpec RequestA AnswerA) α)
    (post : PublicKeyA → α × SLog → OracleComp OracleWorld β) :
    Prod.fst <$> ledgerPreparedRun j main post = preparedRun j main post := by
  simp only [ledgerPreparedRun, preparedRun, map_bind]
  refine bind_congr fun xv => ?_
  obtain ⟨x, v⟩ := xv
  let G : ((α × StateE) × SLog) × QueryCache HashSpec → ProbComp
      ((((PublicKeyA × StateE) × (α × SLog) × β) × QueryCache HashSpec) × View) :=
    fun w => (fun bc => (((x.1, (w.1.1.1, w.1.2), bc.1), bc.2), v)) <$>
      (simulateQ HashSpec.romImpl (post x.1.1 (w.1.1.1, w.1.2))).run w.2
  have h := ledgerRun_erase v (main x.1.1) (x.1.2, [], []) x.2
  calc _ = ((fun z => (((z.1.1, z.1.2.1), z.1.2.2.1), z.2)) <$>
        ((simulateQ (ledgerImpl v) (main x.1.1)).run (x.1.2, [], [])).run x.2) >>= G := by
          simp [G, bind_map_left]
    _ = ((fun z => (((z.1.1.1, z.1.1.2), [] ++ z.1.2), z.2)) <$>
        (simulateQ HashSpec.romImpl ((simulateQ signerImpl (main x.1.1)).run x.1.2).run).run x.2)
          >>= G := by rw [h]
    _ = _ := by
          simp [G, bind_map_left, map_bind, runWithSigner, simulateQ_bind, StateT.run_bind]

end LeanXmssStaged.CappedChain
