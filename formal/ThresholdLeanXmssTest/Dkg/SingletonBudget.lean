module

public import ThresholdLeanXmssTest.Dkg.OneCeremony
public import ThresholdLeanXmssTest.Dkg.TopPaths
public import ThresholdLeanXmssTest.Dkg.Witness

/-!
# The hash count of `dkgReductionTop` at one operator

A forger that starts one ceremony of the top tree and gives a fixed forgery shows that
`genReductionCalls` is too small for one operator.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount

open ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open OracleComp OracleSpec PFunctor.FreeM

attribute [local instance] Classical.propDecidable
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys treeGen genKinds

variable {E : Type} [Field E] [Algebra Bit E] (aes : Aes) (K : Constants single E)

attribute [local irreducible] forgerSetupTop forgerCeremonyRequest genOpened treePhase baseTreeFuel ceremonyRounds

abbrev SingletonBudgetQueries.FSpec := (unifSpec + HashSpec) + ((CeremonySpec single +
    (Tsig.OperatorSpec single + TopSessionSpec single)) + StateSpec Unit)

open SingletonBudgetQueries (FSpec)

/-- The singleton test forger asks for a top ceremony and returns its fixed output. -/
def oneForger (E : Type) (fg : Tsig.Forgery) : DkgForger HashSpec single E where
  net := honestNet
  main := do
    let _ ← (liftM (FSpec.query (.inr (.inl (.inl Tree.top)))) : OracleComp FSpec _)
    pure fg

abbrev SingletonBudgetQueries.ask : FSpec.Domain := .inr (.inl (.inl Tree.top))

open SingletonBudgetQueries (ask)

private theorem one_free (fg : Tsig.Forgery) (p : FSpec.Domain → Prop) [DecidablePred p]
    (hp : ¬ p ask) : IsQueryBoundP (spec := FSpec) (liftM (FSpec.query ask) >>= fun _ => pure fg) p 0 := by
  exact (isQueryBoundP_query_bind_iff (spec := FSpec) p ask _ 0).2 ⟨Or.inl hp,fun _ => isQueryBoundP_pure _ _ _⟩

/-- One ceremony request spends none of the three adversarial budgets. -/
theorem oneForger_budgets (E : Type) (fg : Tsig.Forgery) (circuits : RowCircuits) (settings : Settings) (ceremonies : ℕ) :
    DkgForgerHashBounded circuits settings ceremonies (oneForger E fg) 0 ∧
      DkgForgerRequestBounded (oneForger E fg) 0 ∧ DkgForgerTopBounded (oneForger E fg) 0 := by
  refine ⟨⟨0,0,0,by simp,trivial,fun _ _ => trivial,one_free fg (IsForgerHash HashSpec single Unit) id⟩,one_free fg (IsForgerRequest HashSpec single Unit) id,one_free fg (IsForgerTop HashSpec single Unit) id⟩

omit [Field E] [Algebra Bit E] in
private theorem setup (pub : TopPublic single) (bottom : Fin (2 ^ LAYER_HEIGHT) → Option (Tsig.BottomTree × Digest))
    (s : TableState single) :
    Tracks topCharge ((liftTable (liftSetup (forgerSetupTop (byteWorld aes) noCoalition
      (liftNet (honestNet : NetAdversary HashSpec single E)) pub bottom))).run s)
      fun z _ => ∃ key, z.1.2.2.1 onlyOperator = some key ∧ z.1.2.2.2.held.keys onlyOperator = some key ∧
        z.1.2.2.2.held.kept = [] := by
  apply liftSetup_tracks
  exact fun path => setup_live (E := E) aes pub bottom s path

private theorem main_count (fg : Tsig.Forgery) (data : Dealt single) (seeds : single.Term → Seed)
    (keys : single.Party → Option (Tsig.Keys single)) (st : CeremonyState single Unit Unit)
    (s : TableState single) (key : Tsig.Keys single)
    (hk : keys onlyOperator = some key) (hh : st.held.keys onlyOperator = some key) (hs : st.held.kept = []) :
    ExactCalls topCharge (((simulateQ (forgerTopImpl (byteWorld aes) noCoalition K testCircuits testSettings
      1 data seeds keys (oneForger E fg)) (oneForger E fg).main).run' st).run s) 23265278 := by
  let impl : QueryImpl FSpec (StateT (CeremonyState single Unit Unit) (TopTableM single)) :=
    forgerTopImpl (byteWorld aes) noCoalition K testCircuits testSettings 1 data seeds keys (oneForger E fg)
  change ExactCalls topCharge (((simulateQ impl (liftM (FSpec.query ask) >>= fun _ => pure fg)).run' st).run s) _
  rw [pureAfterQuery]
  refine Tracks.bind (liftSetup_tracks _ _ (request_exact aes K data seeds keys st s key key hk hh (by simp [hs]))) ?_
  rintro v _ rfl
  exact tracks_pure _ rfl

/-- On every external path the one-ceremony reduction spends the full singleton charge. -/
theorem oneForger_exact (fg : Tsig.Forgery) (pub : TopPublic single) :
    ExactCalls topCharge ((dkgReductionTop noCoalition K testCircuits testSettings 1 aes (oneForger E fg)).main pub)
      23265278 := by
  let run := (dkgReductionTop noCoalition K testCircuits testSettings 1 aes (oneForger E fg)).main pub
  have lower : Tracks topCharge run (fun _ n => 23265278 ≤ n) := by
    simp only [run,dkgReductionTop,dkgReductionTopIn]
    rw [StateT.run'_eq]
    simp only [StateT.run_bind,
      map_eq_bind_pure_comp,bind_assoc]
    refine Tracks.bind (Q := fun _ _ => True) (fun _ => trivial) ?_
    rintro ⟨bottom,t⟩ b _
    refine Tracks.bind (setup (E := E) aes pub bottom t) ?_
    rintro ⟨⟨data,seeds,keys,st⟩,t'⟩ c ⟨key,hk,hh,hs⟩
    refine Tracks.bind (main_count aes K fg data seeds keys st t' key hk hh hs) ?_
    rintro _ _ rfl
    exact tracks_pure _ (by omega)
  have upper := reduction_count aes noCoalition K testCircuits testSettings 1 (oneForger E fg) 0
    (oneForger_budgets E fg testCircuits testSettings 1).1 pub
  intro path
  have hi := charge_le_of_bound _ _ upper path
  rw [(singleton_count single rfl).2.2.1] at hi
  exact Nat.le_antisymm hi (lower path)

/-- At one operator, an extra term of the count `genReductionCalls` for one ceremony is at least
65,534. -/
theorem minimum_extra (extra : ℕ) (h : IsQueryBoundP
    ((dkgReductionTop noCoalition K testCircuits testSettings 1 aes (oneForger E testForgery)).main testPublic)
      (IsTopForgerHash HashSpec single) (genReductionCalls single + extra)) : 65534 ≤ extra := by
  obtain ⟨p⟩ := topPath ((dkgReductionTop noCoalition K testCircuits testSettings 1 aes (oneForger E testForgery)).main testPublic)
  have hi := charge_le_of_bound _ _ h p
  have he := oneForger_exact aes K testForgery testPublic p
  change Path.charge topCharge _ p ≤ _ at hi
  rw [he,(singleton_count single rfl).2.1] at hi
  omega

/-- The hash clause `DkgReductionTopHash` is false for one operator, one ceremony and no hash call of
the forger. -/
theorem singleton_refutes : ¬ DkgReductionTopHash aes K testCircuits testSettings 1 := by
  intro h
  have hb := h noCoalition (oneForger E testForgery) 0 (oneForger_budgets E testForgery testCircuits testSettings 1).1 testPublic
  have hex := minimum_extra aes K 0 (by simpa only [Nat.zero_add,Nat.one_mul,Nat.add_zero] using hb)
  omega

/-- The counterexample has an inhabited choice of check field and public constants for every AES. -/
theorem concrete_refutes : ¬ DkgReductionTopHash aes testConstants testCircuits testSettings 1 :=
  singleton_refutes aes testConstants

def onAdmission {α : Type} (limit : ℕ) (st : CeremonyState single Unit Unit) (x : TopTableM single α) :
    TopTableM single α := StateT.mk fun s => do
  let z ← x.run s
  if st.held.kept.length < limit then
    let _ ← liftM ((TopForgerSpec single).query (.inl (.inr [])))
    pure z
  else pure z

def extraImpl (limit : ℕ)
    (impl : QueryImpl FSpec (StateT (CeremonyState single Unit Unit) (TopTableM single))) :
    QueryImpl FSpec (StateT (CeremonyState single Unit Unit) (TopTableM single)) := fun q =>
  match q with
  | .inr (.inl (.inl tree)) => StateT.mk fun st => onAdmission limit st ((impl (.inr (.inl (.inl tree)))).run st)
  | q => impl q

/-- The test reduction adds one external hash at every admitted ceremony request of its forger. -/
def extraReduction (fg : Tsig.Forgery) : TopForger HashSpec single where
  main pub := (do
    let bottom ← liftTable (treePhase (C := single))
    let (data,seeds,keys,st) ← liftTable (liftSetup (forgerSetupTop (byteWorld aes) noCoalition
      (liftNet (oneForger E fg).net) pub bottom))
    let impl := forgerTopImpl (byteWorld aes) noCoalition K testCircuits testSettings 1 data seeds keys (oneForger E fg)
    (simulateQ (extraImpl 1 impl) (oneForger E fg).main).run' st).run' ⟨∅,∅,∅,[],[]⟩

private theorem extraMain (fg : Tsig.Forgery) (data : Dealt single) (seeds : single.Term → Seed)
    (keys : single.Party → Option (Tsig.Keys single)) (st : CeremonyState single Unit Unit)
    (s : TableState single) (key : Tsig.Keys single)
    (hk : keys onlyOperator = some key) (hh : st.held.keys onlyOperator = some key) (hs : st.held.kept = []) :
    ExactCalls topCharge (((simulateQ (extraImpl 1 (forgerTopImpl (byteWorld aes) noCoalition K testCircuits
      testSettings 1 data seeds keys (oneForger E fg))) (oneForger E fg).main).run' st).run s) 23265279 := by
  let impl : QueryImpl FSpec (StateT (CeremonyState single Unit Unit) (TopTableM single)) :=
    forgerTopImpl (byteWorld aes) noCoalition K testCircuits testSettings 1 data seeds keys (oneForger E fg)
  change ExactCalls topCharge (((simulateQ (extraImpl 1 impl) (liftM (FSpec.query ask) >>= fun _ => pure fg)).run' st).run s) _
  rw [pureAfterQuery]
  simp only [extraImpl,ask,onAdmission,StateT.run_mk,hs,List.length_nil,Nat.zero_lt_one,ite_true,bind_assoc]
  refine Tracks.bind (liftSetup_tracks _ _ (request_exact aes K data seeds keys st s key key hk hh (by simp [hs]))) ?_
  rintro z _ rfl
  refine Tracks.bind (tracks_query _ (fun _ => rfl : ∀ _ : HashSig.HashOutput, topCharge (C := single) (.inl (.inr [])) = 1)) ?_
  rintro _ _ rfl
  exact tracks_pure _ rfl

/-- A changed reduction with one more hash call for each ceremony breaks the hash count with the
extra term for one operator. -/
theorem extraReduction_exceeds (fg : Tsig.Forgery) (pub : TopPublic single) :
    ¬ IsQueryBoundP ((extraReduction aes K fg).main pub) (IsTopForgerHash HashSpec single) 23265278 := by
  have lower : Tracks topCharge ((extraReduction aes K fg).main pub) (fun _ n => 23265279 ≤ n) := by
    simp only [extraReduction]
    rw [StateT.run'_eq]
    simp only [StateT.run_bind,map_eq_bind_pure_comp,bind_assoc]
    refine Tracks.bind (Q := fun _ _ => True) (fun _ => trivial) ?_
    rintro ⟨bottom,t⟩ b _
    refine Tracks.bind (setup (E := E) aes pub bottom t) ?_
    rintro ⟨⟨data,seeds,keys,st⟩,t'⟩ c ⟨key,hk,hh,hs⟩
    refine Tracks.bind (extraMain aes K fg data seeds keys st t' key hk hh hs) ?_
    rintro _ _ rfl
    exact tracks_pure _ (by omega)
  intro hb
  obtain ⟨p⟩ := topPath ((extraReduction aes K fg).main pub)
  exact (Nat.not_succ_le_self 23265278) ((lower p).trans (charge_le_of_bound _ _ hb p))

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount
