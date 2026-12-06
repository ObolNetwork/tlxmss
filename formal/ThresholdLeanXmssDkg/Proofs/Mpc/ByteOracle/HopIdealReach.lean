module

public import ThresholdLeanXmssDkg.Proofs.Mpc.ByteOracle.HopIdeal

/-!
# The calls by name of the ideal game

On a table of placeholders that avoids the real keys and the dealt keys, the ideal phase by name on
all names makes only calls by name (`reach_namedIn_idealKeysNamedPhase`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

section Delivered

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}
  {D : Coalition C} {Pl : (unifSpec + hs).Domain → Prop}
  (hash : Hash C (OracleComp (unifSpec + hs))) (F : MpcFamily C) (mode : ReshareMode)
  (sessions : ℕ)
  (program : ℕ → F.Request → OracleComp (unifSpec + hs) (C.Party → PartyM hs C E RealSpec F.Out))

/-- If the honest programs, dealer tree, votes, adversary rounds and auxiliary answers respect
the query predicate, delivery preserves it through the adversary's main program. -/
private theorem AnySpec.deliveredImpl_reach (hprog : ProgramOk D Pl program)
    (hvote : ∀ publicParam tree t, Reach Pl (fun _ => True) (F.runVote hash publicParam tree t))
    (hdealer : ∀ publicParam seeds tree,
      Reach Pl (fun _ => True) (F.evaluate hash.toHash publicParam seeds tree))
    {X : MpcAux hs F} (A : MpcAdversary hs F E X)
    (hnet : ∀ state sent, Reach Pl (fun _ => True) (A.net.round state sent))
    (hX : ∀ held state x, Reach Pl (fun _ => True) (X.answer held state x))
    (t : ((unifSpec + hs) + ((SessionSpec F + X.spec) + StateSpec A.net.State)).Domain)
    (ht : ∀ q, t = .inl q → Pl q) (st : SessionState F A.net.State X.State) :
    Reach Pl (fun _ => True)
      ((deliveredImpl publicRoles hash mode D sessions program noMonitor A
        t).run st) := by
  have himpl := AnySpec.mpcImpl_reach hash F mode sessions program
    noMonitor hprog (fun _ _ _ => reach_pure trivial) hvote A hnet hX
  rcases t with q | (tree | x) | (_ | state)
  · exact himpl (.inl q) ht st
  · show Reach _ _ ((deliveredRequest publicRoles hash mode D sessions program
      noMonitor A.net tree).run st)
    unfold deliveredRequest
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    refine reach_bind _ _ (AnySpec.sessionRequest_reach hash F mode sessions program
      noMonitor hprog (fun _ _ _ => reach_pure trivial) hvote A.net hnet tree st)
      fun r _ => ?_
    split_ifs
    · simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure, publicRoles,
        bind_assoc, pure_bind]
      exact reach_bind _ _ (hdealer _ _ _) fun _ _ => reach_pure trivial
    · exact reach_pure trivial
  · exact himpl (.inr (.inl (.inr x))) ht st
  · exact himpl (.inr (.inr .read)) ht st
  · exact himpl (.inr (.inr (.write state))) ht st

end Delivered

variable {C : Committee} {E : Type}

/-- The dealt keys of dealt keys are the dealt keys of the last values. -/
private theorem dealtOf_dealtOf (D : Coalition C) {S : Type} (x : S × (C.Party → Option (Tsig.Keys C)) × Bool)
    (fresh fresh' : C.Term → Seed) (pairs pairs' : C.Pair → Seed) :
    dealtOf D ((x.1, dealtOf D (x, fresh', pairs'), x.2.2), fresh, pairs) =
      dealtOf D (x, fresh, pairs) := by
  funext i
  exact map_hiddenKeys_hiddenKeys D fresh fresh' pairs pairs' i (x.2.1 i)

/-- Under the committee size bound, two disjoint placeholder tables can avoid both sets of keys.
-/
private theorem exists_two_placeholders_two_keys (hn : C.n ≤ 32) (keys keys' : C.Party → Option (Tsig.Keys C)) :
    ∃ p v, (Placeholders keys p ∧ Placeholders keys' p) ∧ (Placeholders keys v ∧ Placeholders keys' v) ∧
      ∀ n m, p n ≠ v m := by
  obtain ⟨p, hp⟩ := exists_placeholders_two_keys hn keys keys'
  have hT : Fintype.card C.Term ≤ 2 ^ 32 :=
    card_term_le_pow.trans (Nat.pow_le_pow_right (by norm_num) hn)
  have hroom : (heldKeySet keys ∪ heldKeySet keys' ∪ Finset.univ.image p).card +
      Fintype.card (KeyName C) ≤ 2 ^ 256 := by
    have h0 := Finset.card_union_le (heldKeySet keys ∪ heldKeySet keys') (Finset.univ.image p)
    have h0' := Finset.card_union_le (heldKeySet keys) (heldKeySet keys')
    have h1 := card_heldKeySet_le keys
    have h1' := card_heldKeySet_le keys'
    have h2 := card_keyName_le (C := C)
    have h5 : (Finset.univ.image p).card ≤ Fintype.card (KeyName C) :=
      Finset.card_image_le.trans (by simp)
    have h3 : C.n * (Fintype.card C.Term + C.n) ≤ 32 * (2 ^ 32 + 32) :=
      Nat.mul_le_mul hn (Nat.add_le_add hT hn)
    have h4 : C.n * C.n ≤ 32 * 32 := Nat.mul_le_mul hn hn
    omega
  obtain ⟨v, hinj, hR⟩ := exists_injective_avoid _ hroom
  have hA : ∀ n s, s ∈ heldKeySet keys → v n ≠ s := fun n s hs h =>
    hR n (Finset.mem_union_left _ (Finset.mem_union_left _ (h ▸ hs)))
  have hB : ∀ n s, s ∈ heldKeySet keys' → v n ≠ s := fun n s hs h =>
    hR n (Finset.mem_union_left _ (Finset.mem_union_right _ (h ▸ hs)))
  refine ⟨p, v, hp, ⟨⟨hinj, fun n => hA n _ (Finset.mem_insert_self _ _), fun i k hk n =>
      ⟨fun T => hA n _ ((mem_heldKeySet hk).1 T), fun j => hA n _ ((mem_heldKeySet hk).2 j)⟩⟩,
    ⟨hinj, fun n => hB n _ (Finset.mem_insert_self _ _), fun i k hk n =>
      ⟨fun T => hB n _ ((mem_heldKeySet hk).1 T), fun j => hB n _ ((mem_heldKeySet hk).2 j)⟩⟩⟩,
    fun n m h => hR m (Finset.mem_union_right _ (Finset.mem_image.2 ⟨n, Finset.mem_univ _, h⟩))⟩

variable {F : MpcFamily C} in
/-- The tree of the dealer by name makes only byte calls by name of names of `names` off the stream
cells. -/
private theorem reach_namedByteIn_evaluate (aes : Aes) (D : Coalition C) (p : KeyName C → Seed)
    (names : Finset (KeyName C)) (publicParam : PublicParam) (seeds : C.Term → Seed) (tree : F.Request) :
    Reach (NamedByteIn (Q := KeyCell C) names) (fun _ => True)
      (F.evaluate (namedHash aes D p names).toHash publicParam seeds tree) :=
  reach_of_allQueries _ (MpcFamily.evaluate_allQueries _ _ _
    (fun _ => allQueriesSatisfy_of_reach _ (reach_namedByteIn_liftNamed names _))
    (fun seed x => allQueriesSatisfy_of_reach _ (reach_namedByteIn_namedHash_prf aes D names p seed x))
    _ _ _)

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] (aes : Aes) (K : Constants C E)
  (F : MpcFamily C) (keyed : F.KeyCellsFree) (mode : ReshareMode) (sessions : ℕ)

omit [Fintype E] [DecidableEq E] in
/-- If the dealer programs respect the byte query restriction, each byte call by name in the
ideal phase uses an allowed name and avoids stream cells. -/
private theorem reach_namedByteIn_idealKeysNamedPhase (D : Coalition C) (names : Finset (KeyName C))
    (p : KeyName C → Seed) {X : KeyedAux HashSpec F}
    (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash))
    (state : A.liftStreams.net.State) (dealer seeds : C.Term → Seed)
    (keys held : C.Party → Option (Tsig.Keys C)) (ok : Bool)
    (hprog : ProgramOk D (NamedByteIn (Q := KeyCell C) names)
      (dealerSessionParties F (namedHash aes D p names) K mode D dealer seeds
        (committed ok keys))) :
    Reach (NamedByteIn (Q := KeyCell C) names) (fun _ => True)
      (idealKeysNamedPhase aes D names p K F mode sessions A state dealer seeds keys
        held ok) := by
  unfold idealKeysNamedPhase
  exact reach_map _ (reach_simulateQ_run _ _ (fun t ht s =>
    AnySpec.deliveredImpl_reach (namedHash aes D p names) F mode sessions _ hprog
      (reach_namedByteIn_genVote aes D p names) (reach_namedByteIn_evaluate aes D p names)
      (A.liftStreams.withNamed (namedAnswer aes D names p X))
      (fun _ _ => reach_namedByteIn_liftNamed names _)
      (fun held state x => reach_namedByteIn_namedAnswer aes D names p X held state x) t ht s)
    _ (reach_withNamed_main names _ _) _) fun _ _ => trivial

include keyed in
omit [Fintype E] [DecidableEq E] in
/-- **The real simulated programs stay off the stream cells of `v`**, when each hidden name of the
honest keys holds its value of `v` and each other key is no value of `v`. -/
private theorem simulatedParties_avoidCells (D : Coalition C) (v : KeyName C → Seed) (seeds : C.Term → Seed)
    (publicTree : F.Out) (keys : C.Party → Option (Tsig.Keys C))
    (hkeys : ∀ i k, i ∉ D.1 → keys i = some k →
      CtxOk (fun n k' => (Hidden D n → k' = v n) ∧ (¬ Hidden D n → ∀ m, k' ≠ v m))
        (contextOf i k))
    (session : ℕ) (tree : F.Request) :
    Reach (AvoidCells v) (fun ps => ∀ i, i ∉ D.1 → POk (AvoidCells v) (ps i))
      (simulatedSessionParties F (hiddenHash (romHash C aes) D) K mode D seeds
        publicTree keys session tree) := by
  unfold simulatedSessionParties Program.clear
  exact reach_bind _ _ (reach_of_allQueries _ (allQueries_clearFrom_avoidCells aes D v _ _ _
    (keyed.program_lanesOff _ _) _)) fun clear _ => reach_pure fun i hi =>
    emulatedParty_ok aes K F keyed mode D _ _ (callsOk_avoidCells aes D v) _ session i (keys i)
      tree fun k hk => hkeys i k hi hk

include keyed in
omit [Fintype E] [DecidableEq E] in
/-- **The programs of the dealer by name make no byte call by name at a stream cell**, for each
table of placeholders `p` on `names` and each table `v` whose values are no key of the seed
generation. The tree of the dealer by name makes byte calls by name at byte cells only, and the
real simulated programs on the keys after `p n ↦ v n` stay off the stream cells of `v`. -/
private theorem dealerSessionParties_namedByteSome (D : Coalition C) {S : Type}
    (names : Finset (KeyName C)) (p v : KeyName C → Seed)
    (x : S × (C.Party → Option (Tsig.Keys C)) × Bool) (dealer seeds : C.Term → Seed)
    (hp : ∀ n ∈ names, ∀ n' ∈ names, p n = p n' → n = n')
    (hterm : ∀ T, KeyName.term T ∈ names) (hpair : ∀ q, KeyName.pair q ∈ names)
    (hfix : ∀ i k, x.2.1 i = some k → ∀ n ∈ names, (∀ T, p n ≠ k.seed T) ∧
      ∀ j, p n ≠ k.pairKey j)
    (hv : ∀ i k, x.2.1 i = some k → ∀ m, (∀ T, v m ≠ k.seed T) ∧ ∀ j, v m ≠ k.pairKey j) :
    ProgramOk D (NamedByteSome (Q := KeyCell C))
      (dealerSessionParties F (namedHash aes D p names) K mode D dealer seeds
        (committed x.2.2 (dealtOf D (x, fun T => p (.term T), fun q => p (.pair q))))) := by
  intro session tree
  unfold dealerSessionParties
  refine reach_bind _ _ (reach_mono (fun t ht => ?_) (fun _ _ => trivial) _
    (reach_namedByteIn_evaluate aes D p names _ _ _)) fun publicTree _ => ?_
  · rcases t with n | (t | y) | (y | y)
    · trivial
    · trivial
    · trivial
    · trivial
    · exact ht.2
  have hk := committed_dealtOf_placeMap D names p v x (fun T => v (.term T)) (fun q => v (.pair q))
    hp hterm hpair (fun _ => rfl) (fun _ => rfl) hfix
  have hR := simulatedParties_avoidCells aes K F keyed mode D v
    (fun T => placeMap p v names (seeds T)) publicTree
    (fun i => (committed x.2.2 (dealtOf D (x, fun T => p (.term T), fun q => p (.pair q))) i).map
      (relabelKeys (placeMap p v names)))
    (fun i k hi hik => ctxOk_dealt_avoid D x v hv i k hi ((congrFun hk i).symm.trans hik))
    session tree
  have heq : mapParties (namedImpl keyCell v) <$> simulateQ (namedImpl keyCell v)
      (simulatedSessionParties F (namedHash aes D p names) K mode D seeds publicTree
        (committed x.2.2 (dealtOf D (x, fun T => p (.term T), fun q => p (.pair q)))) session
        tree) =
      simulatedSessionParties F (hiddenHash (romHash C aes) D) K mode D
        (fun T => placeMap p v names (seeds T)) publicTree
        (fun i => (committed x.2.2 (dealtOf D (x, fun T => p (.term T), fun q => p (.pair q)))
          i).map (relabelKeys (placeMap p v names))) session tree := by
    rw [simulatedSessionParties_relabel, ← mapDkgHash_namedHash aes D p names v]
    simp only [simulatedSessionParties, simulateQ_bind, simulateQ_pure, map_bind, map_pure,
      mapDkgHash_toHash, simulateQ_programClear, mapParties_def, mapParty_emulatedSessionParty]
  rw [← heq] at hR
  have hN := reach_of_simulateQ_namedImpl keyCell v _ (reach_of_map _ _ hR)
  refine reach_mono (fun t ht => ?_) (fun ps hps i hi => ?_) _ hN
  · rcases t with n | (t | y) | (y | ⟨m, o⟩)
    · trivial
    · trivial
    · trivial
    · trivial
    · rintro rfl
      exact ht m rfl
  · have h1 := reach_of_simulateQ_partyImpl_namedImpl keyCell v _ (hps i hi)
    refine reach_mono (fun t ht q e => ?_) (fun _ h => h) _ h1
    have h2 := ht q e
    rcases q with n | (t | y) | (y | ⟨m, o⟩)
    · trivial
    · trivial
    · trivial
    · trivial
    · rintro rfl
      exact h2 m rfl

include keyed in
omit [DecidableEq E] in
/-- Under each table `v` of placeholders, each call of the ideal phase by name stands for a call
with streams linked to the values `v`, because the ideal phase on the dealt keys of `v` makes only
such calls. -/
private theorem reach_idealKeysNamedPhase_linked (D : Coalition C) (p v : KeyName C → Seed)
    {X : KeyedAux HashSpec F} (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash))
    (y : (A.liftStreams.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) × (C.Term → Seed) ×
      (C.Pair → Seed))
    (hpl : Placeholders y.1.2.1 p) (hpl' : Placeholders (dealtOf D y) p) :
    Reach (fun t => StreamLinked (fun n => Hidden D n ∧
        LiveName D (committed y.1.2.2 (dealtOf D (y.1, fun T => v (.term T), fun q => v (.pair q))))
          n)
      (privVal ⟨fun _ _ => zeroSeed, fun T => v (.term T), fun q => v (.pair q)⟩)
      (namedQuery keyCell v t)) (fun _ => True)
      (idealKeysNamedPhase aes D Finset.univ p K F mode sessions
        A y.1.1 (gameSeeds D (committed y.1.2.2 (dealtOf D y)))
        (gameSeeds D (committed y.1.2.2 (dealtOf D (y.1, fun T => p (.term T),
          fun q => p (.pair q)))))
        (dealtOf D (y.1, fun T => p (.term T), fun q => p (.pair q))) (dealtOf D y) y.1.2.2) := by
  set names : Finset (KeyName C) := Finset.univ
  set y' : (A.liftStreams.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) ×
      (C.Term → Seed) × (C.Pair → Seed) :=
    ((y.1.1, dealtOf D (y.1, fun T => v (.term T), fun q => v (.pair q)), y.1.2.2), y.2.1, y.2.2)
  have hagree := keysAgree_dealt D (y.1, fun T => v (.term T), fun q => v (.pair q))
    (fun _ _ => zeroSeed)
  have hzero : placeMap p v names zeroSeed = zeroSeed := placeMap_of_ne fun n _ => hpl.2.1 n
  have hp : ∀ n ∈ names, ∀ n' ∈ names, p n = p n' → n = n' := fun n _ n' _ h => hpl.1 h
  have hfix : ∀ i k, y.1.2.1 i = some k → ∀ n ∈ names, (∀ T, p n ≠ k.seed T) ∧
      ∀ j, p n ≠ k.pairKey j := fun i k hk n _ => hpl.2.2 i k hk n
  have hfix' : ∀ i k, dealtOf D y i = some k → ∀ n ∈ names, (∀ T, p n ≠ k.seed T) ∧
      ∀ j, p n ≠ k.pairKey j := fun i k hk n _ => hpl'.2.2 i k hk n
  have hdealt : dealtOf D y' = dealtOf D y := dealtOf_dealtOf D y.1 _ _ _ _
  have hkeys := dealtOf_placeMap D names p v y.1 hp (fun _ => Finset.mem_univ _) (fun _ => Finset.mem_univ _) hfix
  have hheld : (fun i => (dealtOf D y i).map (relabelKeys (placeMap p v names))) = dealtOf D y' := by
    rw [hdealt, map_relabelKeys_of_fix _ _ fun i k hk =>
      ⟨fun T => placeMap_of_ne fun n hn => (hfix' i k hk n hn).1 T,
        fun j => placeMap_of_ne fun n hn => (hfix' i k hk n hn).2 j⟩]
  have hdealer : (fun T => placeMap p v names (gameSeeds D (committed y.1.2.2 (dealtOf D y)) T)) =
      gameSeeds D (committed y'.1.2.2 (dealtOf D y')) := by
    funext T
    rw [hdealt, ← gameSeeds_relabel _ hzero, committed_placeMap names p v
      ((y.1.1, dealtOf D y, y.1.2.2) : _ × _ × _) hfix']
  have hseeds : (fun T => placeMap p v names (gameSeeds D (committed y.1.2.2
      (dealtOf D (y.1, fun T => p (.term T), fun q => p (.pair q)))) T)) =
      gameSeeds D (committed y'.1.2.2 y'.1.2.1) := by
    funext T
    rw [← gameSeeds_relabel _ hzero, committed_dealtOf_placeMap D names p v y.1 _ _ hp
      (fun _ => Finset.mem_univ _) (fun _ => Finset.mem_univ _) (fun _ => rfl) (fun _ => rfl) hfix]
  have hmain : Reach (StreamLinked (fun n => Hidden D n ∧
      LiveName D (committed y.1.2.2 (dealtOf D (y.1, fun T => v (.term T), fun q => v (.pair q))))
        n)
      (privVal ⟨fun _ _ => zeroSeed, fun T => v (.term T), fun q => v (.pair q)⟩)) (fun _ => True)
      (idealMainPhase aes K F mode sessions D A y') :=
    reach_map _ (reach_simulateQ_run MainOk _ (fun t ht s =>
      deliveredImpl_streamLinked aes F keyed mode sessions D _ _ _
        (dealerParties_streamLinked aes K F keyed mode D _ _ _ _ _
          (keysAgree_live hagree)) A t ht s)
      _ (reach_liftStreams_main A) _) fun _ _ => trivial
  rw [idealMainPhase_eq_keysNamed aes D names p K F mode sessions A v y' _ _ _ _ hzero
    hkeys hheld hdealer hseeds] at hmain
  exact reach_of_simulateQ_namedImpl keyCell v _ hmain

include keyed in
omit [DecidableEq E] in
/-- Under the committee bound, placeholders that avoid real and dealt keys restrict ideal stream
calls to hidden names with matching keys. -/
private theorem reach_namedStreamIn_idealKeysNamedPhase (hn : C.n ≤ 32) (D : Coalition C)
    (p : KeyName C → Seed) {X : KeyedAux HashSpec F}
    (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash))
    (y : (A.liftStreams.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) × (C.Term → Seed) ×
      (C.Pair → Seed))
    (hpl : Placeholders y.1.2.1 p) (hpl' : Placeholders (dealtOf D y) p) :
    Reach (NamedStreamIn D) (fun _ => True)
      (idealKeysNamedPhase aes D Finset.univ p K F mode sessions
        A y.1.1 (gameSeeds D (committed y.1.2.2 (dealtOf D y)))
        (gameSeeds D (committed y.1.2.2 (dealtOf D (y.1, fun T => p (.term T),
          fun q => p (.pair q)))))
        (dealtOf D (y.1, fun T => p (.term T), fun q => p (.pair q))) (dealtOf D y) y.1.2.2) := by
  obtain ⟨v1, v2, h1, h2, hdisj⟩ := exists_two_placeholders_two_keys hn y.1.2.1 (dealtOf D y)
  have hval : ∀ (v : KeyName C → Seed) m, Hidden D m →
      privVal ⟨fun _ _ => zeroSeed, fun T => v (.term T), fun q => v (.pair q)⟩ m = v m := by
    intro v m hm
    rcases m with _ | T | q
    exacts [hm.elim, rfl, rfl]
  have hr := fun v => reach_idealKeysNamedPhase_linked aes K F keyed mode sessions D p v A y
    hpl hpl'
  refine reach_mono (fun t ht => ?_) (fun _ _ => trivial) _ (reach_and _ (hr v1) (hr v2))
  rcases t with n | (t | y) | (y | y)
  · trivial
  · trivial
  · obtain ⟨⟨⟨hh, -⟩, e1⟩, ⟨-, e2⟩⟩ := ht
    rw [hval v1 _ hh] at e1
    rw [hval v2 _ hh] at e2
    exact hdisj _ _ (e1.symm.trans e2)
  · obtain ⟨⟨⟨hh, -⟩, e1⟩, -⟩ := ht
    rw [hval v1 _ hh] at e1
    exact ⟨hh, h1.1.1 e1⟩
  · trivial

include keyed in
omit [DecidableEq E] in
/-- Under the committee bound, the ideal phase on all names makes only allowed calls when its
placeholders avoid real and dealt keys. -/
private theorem reach_namedIn_idealKeysNamedPhase (hn : C.n ≤ 32) (D : Coalition C)
    (p : KeyName C → Seed) {X : KeyedAux HashSpec F}
    (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash))
    (y : (A.liftStreams.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) × (C.Term → Seed) ×
      (C.Pair → Seed))
    (hpl : Placeholders y.1.2.1 p) (hpl' : Placeholders (dealtOf D y) p) :
    Reach (NamedIn Finset.univ) (fun _ => True)
      (idealKeysNamedPhase aes D Finset.univ p K F mode sessions
        A y.1.1 (gameSeeds D (committed y.1.2.2 (dealtOf D y)))
        (gameSeeds D (committed y.1.2.2 (dealtOf D (y.1, fun T => p (.term T),
          fun q => p (.pair q)))))
        (dealtOf D (y.1, fun T => p (.term T), fun q => p (.pair q))) (dealtOf D y) y.1.2.2) :=
  by
  obtain ⟨v, -, hv, -, -⟩ := exists_two_placeholders hn y.1.2.1
  have hprog := AnySpec.programOk_mono (fun t (ht : NamedByteSome t) => (show
    NamedByteIn (Q := KeyCell C) Finset.univ t by
      rcases t with n | (t | y) | (y | y)
      · trivial
      · trivial
      · trivial
      · trivial
      · exact ⟨Finset.mem_univ _, ht⟩))
    (dealerSessionParties_namedByteSome aes K F keyed mode D Finset.univ p v y.1
      (gameSeeds D (committed y.1.2.2 (dealtOf D y)))
      (gameSeeds D (committed y.1.2.2 (dealtOf D (y.1, fun T => p (.term T),
        fun q => p (.pair q)))))
      (fun n _ n' _ h => hpl.1 h) (fun _ => Finset.mem_univ _) (fun _ => Finset.mem_univ _)
      (fun i k hk n _ => hpl.2.2 i k hk n) (fun i k hk m => hv.2.2 i k hk m))
  refine reach_mono (fun t ht => ?_) (fun _ _ => trivial) _ (reach_and _
    (reach_namedStreamIn_idealKeysNamedPhase aes K F keyed mode sessions hn D p A y hpl hpl')
    (reach_namedByteIn_idealKeysNamedPhase aes K F mode sessions D _ p A y.1.1 _ _ _ _
      y.1.2.2 hprog))
  rcases t with n | (t | y) | (y | y)
  · trivial
  · trivial
  · exact ht.1.elim
  · exact ⟨Finset.mem_univ _, ht.1.2⟩
  · exact ht.2

variable (Th : HashInput → HashOutput)

include keyed in
omit [DecidableEq E] in
/-- Seed hiding and the query count imply the ideal hit bound using the query restriction of the
ideal phase. -/
theorem idealHitBounded_of_seedHides_count
    (seed : IdealSeedHides aes Th K F mode sessions)
    (hcount : ∀ (D : Coalition C) (X : KeyedAux HashSpec F)
      (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash)) (step main asked answer : ℕ),
      (∀ state sent, IsQueryBoundP (A.net.round state sent) (IsNetHash HashSpec) step) →
      IsQueryBoundP A.main (IsMpcMainHash HashSpec F (X.toAux (romHash C aes).toHash) A.net.State)
        main →
      IsQueryBoundP A.main (IsMpcAuxQuery HashSpec F (X.toAux (romHash C aes).toHash) A.net.State)
        asked →
      (∀ held state x, IsQueryBoundP ((X.toAux (romHash C aes).toHash).answer held state x)
        (IsNetHash HashSpec) answer) →
      ∀ (y : (A.liftStreams.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) ×
          (C.Term → Seed) × (C.Pair → Seed)) (p : KeyName C → Seed),
        Placeholders y.1.2.1 p → Placeholders (dealtOf D y) p →
        ∃ Fs : Finset Seed, Fs.card ≤ heldKeyCount C + prssKeyCount C ∧
          IsQueryBoundP (idealKeysNamedPhase aes D Finset.univ p K F
            mode sessions A y.1.1 (gameSeeds D (committed y.1.2.2 (dealtOf D y)))
            (gameSeeds D (committed y.1.2.2 (dealtOf D (y.1, fun T => p (.term T),
              fun q => p (.pair q)))))
            (dealtOf D (y.1, fun T => p (.term T), fun q => p (.pair q))) (dealtOf D y) y.1.2.2)
            (KeyedByte (C := C) (keyCell (C := C)) Fs)
            (sessions * (F.fuel mode + 1) * step + main + asked * answer)) :
    IdealHitBounded aes Th K F mode sessions :=
  idealHitBounded_of_seedHides aes Th K F mode sessions seed
    (fun hn D _ A y p hpl hpl' => reach_namedIn_idealKeysNamedPhase aes K F keyed mode
      sessions hn D p A y hpl hpl')
    hcount

end ThresholdLeanXmss.Mpc
