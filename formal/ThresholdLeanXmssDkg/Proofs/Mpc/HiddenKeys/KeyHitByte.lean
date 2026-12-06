module

public import ThresholdLeanXmssDkg.Proofs.Mpc.HiddenKeys.KeyHitPlace
public import ThresholdLeanXmssDkg.Proofs.Mpc.HiddenKeys.KeyHitNet

/-!
# Named byte calls on placeholder keys

The adversary's own calls and the vote introduce no byte calls by name. The emulated operators
inherit query restrictions from their keys and hash operations.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E : Type}

/-- A computation of the world with the stream oracle makes no byte call by name. -/
theorem reach_namedByteIn_liftNamed {Q : Type} (names : Finset (KeyName C)) {α : Type}
    (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α) :
    Reach (NamedByteIn (Q := Q) names) (fun _ => True)
      (simulateQ (liftNamed (C := C) (Q := Q)) oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact reach_pure trivial
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map]
    rcases t with n | x
    · exact reach_query_bind _ _ trivial ih
    · exact reach_query_bind _ _ trivial ih

variable {F : MpcFamily C} in
/-- The adversary by name makes no byte call by name in its own calls. -/
theorem reach_withNamed_main {Q : Type} (names : Finset (KeyName C))
    {X : MpcAux (StreamWorld HashSpec C) F} (A : MpcAdversary (StreamWorld HashSpec C) F E X)
    (answer : SessionHeld F → X.State → (x : X.Query) → OracleComp (NamedWorld C Q) (X.spec x × X.State)) :
    Reach (fun t => ∀ q, t = .inl q → NamedByteIn (Q := Q) names q) (fun _ => True)
      (A.withNamed answer).main := by
  unfold MpcAdversary.withNamed
  dsimp only
  refine reach_of_allQueries _ ?_
  induction A.main using OracleComp.inductionOn with
  | pure b => simp
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_query]
    rcases t with (n | x) | t
    · exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2 fun q hq => by
        cases hq
        trivial) fun u => ih u
    · exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2 fun q hq => by
        cases hq
        trivial) fun u => ih u
    · exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2 fun q hq => by
        cases hq) fun u => ih u

/-- A call that is no byte call at the stream cell of a value of `v`. -/
def AvoidCells (v : KeyName C → Seed) : (unifSpec + StreamWorld HashSpec C).Domain → Prop
  | .inr (.inl x) => ∀ m, x ≠ streamCell (C := C) (v m)
  | _ => True

/-- A computation on the byte oracle off the stream cells of `v` stays off them in the world with
the stream oracle. -/
private theorem allQueries_liftStreams_avoidCells (v : KeyName C → Seed) {β : Type}
    (oa : OracleComp (unifSpec + HashSpec) β)
    (h : AllQueriesSatisfy oa fun t => ∀ x, t = .inr x → ∀ m, x ≠ streamCell (C := C) (v m)) :
    AllQueriesSatisfy (Dkg.liftStreams (C := C) oa) (AvoidCells v) := by
  exact Dkg.allQueries_liftStreams h (fun _ _ => trivial) (fun x hx => hx x rfl)

private theorem reach_liftStreams_avoidCells (v : KeyName C → Seed) {β : Type}
    (oa : OracleComp (unifSpec + HashSpec) β)
    (h : AllQueriesSatisfy oa fun t => ∀ x, t = .inr x → ∀ m, x ≠ streamCell (C := C) (v m)) :
    Reach (AvoidCells v) (fun _ => True) (Dkg.liftStreams (C := C) oa) :=
  reach_of_allQueries _ (allQueries_liftStreams_avoidCells v oa h)

/-- The calls off the stream cells of `v` allow each stream of a hidden name, and each stream of a
known name under a key that is no value of `v`. -/
theorem callsOk_avoidCells (aes : Aes) (D : Coalition C) (v : KeyName C → Seed) :
    CallsOk aes D (AvoidCells v)
      (fun n k => (Hidden D n → k = v n) ∧ (¬ Hidden D n → ∀ m, k ≠ v m)) := by
  refine ⟨fun _ => trivial, fun x hx m => hx (v m), fun name key hk ρ idx position => ?_⟩
  show Reach _ _ (if Hidden D name then _ else _)
  split_ifs with hn
  · exact (reach_query_bind (spec := unifSpec + StreamWorld HashSpec C) (Pq := AvoidCells v)
      (Q := fun _ => True) (.inr (.inr ((name, key), ρ, idx, position))) pure trivial
      fun _ => trivial : _)
  · refine reach_liftStreams_avoidCells v _ ?_
    rw [romHash_stream_eq]
    refine allQueries_map _ ((allQueriesSatisfy_query_iff _ _).2 fun x hx m e => ?_)
    cases hx
    exact hk.2 hn m (streamCell_injective e)

/-- The clear evaluation of a program whose public steps ask only lane inputs off the stream cells
stays off the stream cells of `v`. -/
theorem allQueries_clearFrom_avoidCells (aes : Aes) (D : Coalition C) (v : KeyName C → Seed)
    {P : Type} (seeds : C.Term → Seed) (second : Option (C.Term → Seed)) :
    ∀ (p : Program P), (∀ i ∈ p, i.Admissible (LanesOff (C := C))) → ∀ cs : ClearState P,
      AllQueriesSatisfy (p.clearFrom (hiddenHash (romHash C aes) D).toHash seeds second cs)
        (AvoidCells v) := by
  have hprf : ∀ seed x, AllQueriesSatisfy ((hiddenHash (romHash C aes) D).toHash.prf seed x)
      (AvoidCells v) := fun seed x =>
    allQueries_liftStreams_avoidCells v _ ((romHash_prf_offCells aes seed x).mono
      fun t ht y e m => by
        subst e
        exact ht (v m))
  have hF : ∀ (seeds : C.Term → Seed) x,
      AllQueriesSatisfy (Tsig.F (hiddenHash (romHash C aes) D).toHash seeds x) (AvoidCells v) :=
    fun seeds x => allQueriesSatisfy_bind (allQueries_mapM _ (fun T => hprf (seeds T) x) _)
      fun _ => allQueriesSatisfy_pure _ _
  have hclear : ∀ (cs : ClearState P) (i : Instr P), i.Admissible (LanesOff (C := C)) →
      AllQueriesSatisfy (i.clear (hiddenHash (romHash C aes) D).toHash seeds second cs)
        (AvoidCells v) := by
    intro cs i hi
    cases i with
    | input block select =>
      cases second with
      | none =>
        simp only [Instr.clear, pure_bind]
        exact allQueriesSatisfy_bind (allQueries_mapM _ (hF seeds) _) fun _ =>
          allQueriesSatisfy_pure _ _
      | some seeds' =>
        simp only [Instr.clear]
        exact allQueriesSatisfy_bind (allQueries_mapM _ (hF seeds) _) fun _ =>
          allQueriesSatisfy_bind (allQueries_mapM _ (hF seeds') _) fun _ =>
            allQueriesSatisfy_pure _ _
    | «public» step =>
      refine allQueriesSatisfy_bind ?_ fun _ => allQueriesSatisfy_pure _ _
      refine (publicImpl_allQueries aes D _ (hi.publicQueries cs.pub)).mono fun t ht => ?_
      rcases t with n | b | x
      · exact ht.elim
      · obtain ⟨x, hx, rfl⟩ := ht
        exact fun m => hx (v m)
      · exact ht.elim
    | _ => exact allQueriesSatisfy_pure _ _
  intro p
  induction p with
  | nil => intro _ cs; exact allQueriesSatisfy_pure _ _
  | cons i p ih =>
    intro hp cs
    simp only [Program.clearFrom, List.foldlM_cons]
    refine allQueriesSatisfy_bind ?_ fun cs' =>
      ih (fun j hj => hp j (List.mem_cons_of_mem _ hj)) cs'
    unfold Instr.clearStep
    split_ifs
    · exact allQueriesSatisfy_pure _ _
    · refine allQueriesSatisfy_bind (hclear cs i (hp i List.mem_cons_self)) fun r => ?_
      cases r <;> exact allQueriesSatisfy_pure _ _

/-- A program of an operator by name reaches with each local call that its calls stand for. -/
theorem reach_of_simulateQ_partyImpl_namedImpl {Q : Type} (cell : Seed → Q → HashInput)
    (v : KeyName C → Seed) {Pl : (unifSpec + StreamWorld HashSpec C).Domain → Prop} {β : Type}
    {R : β → Prop} (g : OracleComp (PartySpec (StreamWorld HashSpec C + NamedSpec C Q) C E RealSpec) β)
    (h : Reach (PartyQuery C E Pl) R
      (simulateQ (partyImpl (C := C) (E := E) (G := RealSpec) (namedImpl cell v)) g)) :
    Reach (PartyQuery C E fun t => Pl (namedQuery cell v t)) R g := by
  induction g using OracleComp.inductionOn with
  | pure a =>
    rw [simulateQ_pure] at h
    exact h
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map] at h
    rcases t with (q | outbox) | x
    · rcases q with n | t | y | y <;>
      · simp only [partyImpl, namedImpl] at h
        obtain ⟨h1, h2⟩ := h
        exact ⟨fun q' e => by
          cases e
          exact h1 _ rfl, fun u => ih u (h2 u)⟩
    · obtain ⟨h1, h2⟩ := h
      exact ⟨fun _ e => (nomatch e), fun u => ih u (h2 u)⟩
    · obtain ⟨h1, h2⟩ := h
      exact ⟨fun _ e => (nomatch e), fun u => ih u (h2 u)⟩

/-- A map of the result keeps the calls. -/
theorem reach_of_map {κ : Type} {spec : OracleSpec κ} {P : κ → Prop} {α β : Type} {R : β → Prop}
    (f : α → β) : ∀ (oa : OracleComp spec α), Reach P R (f <$> oa) → Reach P (fun a => R (f a)) oa
  | .pure _, h => h
  | .liftBind _ k, h => ⟨h.1, fun u => reach_of_map f (k u) (h.2 u)⟩

/-- A byte call by name is no stream cell. Each other call is allowed. -/
def NamedByteSome {Q : Type} : (NamedWorld C Q).Domain → Prop
  | .inr (.inr (.inr x)) => x.2 ≠ none
  | _ => True

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] (aes : Aes) (K : Constants C E)
  (F : MpcFamily C) (keyed : F.KeyCellsFree) (mode : ReshareMode) (sessions : ℕ)

include keyed in
omit [Fintype E] [DecidableEq E] in
/-- An emulated operator whose keys have `Ok` makes only local calls with `Pl`, for each `CallsOk`. -/
theorem emulatedParty_ok (D : Coalition C) (Pl : (unifSpec + StreamWorld HashSpec C).Domain → Prop)
    (Ok : KeyName C → Seed → Prop) (hok : CallsOk aes D Pl Ok) (shifts : List (List Bit))
    (session : ℕ) (i : C.Party) (keys : Option (Tsig.Keys C)) (tree : F.Request)
    (h : ∀ k, keys = some k → CtxOk Ok (contextOf i k)) :
    POk Pl (emulatedSessionParty F (hiddenHash (romHash C aes) D) K mode D shifts session
      i keys tree) := by
  cases keys with
  | none => exact pOk_failure
  | some k =>
    unfold emulatedSessionParty Program.party
    refine POk.bind (exec_ok aes D Pl Ok hok K _ _ _ (keyed.program_lanesOff _ _) _ (h k rfl)) fun s => ?_
    split
    · exact pOk_pure _
    · exact pOk_failure

variable {F} in
/-- The kept shadow keys on the table `v` hold `v n` at each hidden name `n`, and each other key is
no value of `v`, when no value of `v` is a key of the seed generation. -/
theorem ctxOk_dealt_avoid (D : Coalition C) {S : Type} (x : S × (C.Party → Option (Tsig.Keys C)) × Bool)
    (v : KeyName C → Seed)
    (hv : ∀ i k, x.2.1 i = some k → ∀ m, (∀ T, v m ≠ k.seed T) ∧ ∀ j, v m ≠ k.pairKey j) :
    ∀ i k, i ∉ D.1 → committed x.2.2 (dealtOf D (x, fun T => v (.term T), fun q => v (.pair q))) i =
      some k → CtxOk (fun n k' => (Hidden D n → k' = v n) ∧ (¬ Hidden D n → ∀ m, k' ≠ v m))
        (contextOf i k) := by
  intro i k hi hk
  unfold committed at hk
  split_ifs at hk
  obtain ⟨keys, hkeys, rfl⟩ := Option.map_eq_some_iff.1 hk
  unfold CtxOk
  refine ⟨fun T hT => ⟨fun hn => ?_, fun hn m => ?_⟩, fun j hj => ⟨fun hn => ?_, fun hn m => ?_⟩⟩
  · change ¬ KnownTo D.1 T at hn
    change i ∈ C.holders T at hT
    show (if KnownTo D.1 T ∨ i ∉ C.holders T then keys.seed T else v (.term T)) = v (.term T)
    rw [ite_eq_right (not_or.2 ⟨hn, not_not.2 hT⟩)]
  · change ¬ ¬ KnownTo D.1 T at hn
    show (if KnownTo D.1 T ∨ i ∉ C.holders T then keys.seed T else v (.term T)) ≠ v m
    rw [ite_eq_left (Or.inl (not_not.1 hn))]
    exact fun e => (hv i keys hkeys m).1 T e.symm
  · change ¬ j = i at hj
    show (if h : j = i then keys.pairKey j
      else if i ∉ D.1 ∧ j ∉ D.1 then v (.pair (C.pairOf i j (Ne.symm h))) else keys.pairKey j) =
        v (.pair (C.pairOf i j (Ne.symm hj)))
    rw [dite_eq_right hj, ite_eq_left ⟨hi, (hidden_pairOf D (Ne.symm hj) hi).1 hn⟩]
  · change ¬ j = i at hj
    show (if h : j = i then keys.pairKey j
      else if i ∉ D.1 ∧ j ∉ D.1 then v (.pair (C.pairOf i j (Ne.symm h))) else keys.pairKey j) ≠ v m
    rw [dite_eq_right hj, ite_eq_right fun h2 => hn ((hidden_pairOf D (Ne.symm hj) hi).2 h2.2)]
    exact fun e => (hv i keys hkeys m).2 j e.symm

variable {F} in
omit [Fintype E] [DecidableEq E] [Field E] [Algebra Bit E] in
/-- The votes of the hash calls by name make no byte call by name. -/
theorem reach_namedByteIn_genVote (D : Coalition C) (p : KeyName C → Seed)
    (names : Finset (KeyName C)) (publicParam : PublicParam) (tree : F.Request) (t : F.Out) :
    Reach (NamedByteIn (Q := KeyCell C) names) (fun _ => True)
      (F.runVote (namedHash aes D p names) publicParam tree t) := by
  have h : F.runVote (namedHash aes D p names) publicParam tree t =
      simulateQ (liftNamed (C := C) (Q := KeyCell C))
        (F.runVote (hiddenHash (romHash C aes) D) publicParam tree t) := by
    rw [MpcFamily.simulateQ_runVote]
    unfold MpcFamily.runVote
    congr 1
  rw [h]
  exact reach_namedByteIn_liftNamed names _

end ThresholdLeanXmss.Mpc
