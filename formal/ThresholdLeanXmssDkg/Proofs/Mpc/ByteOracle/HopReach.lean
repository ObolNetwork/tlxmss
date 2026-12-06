module

public import ThresholdLeanXmssDkg.Proofs.Mpc.ByteOracle.HopReal
public import ThresholdLeanXmssDkg.Proofs.Mpc.HiddenKeys.KeyHitByte

/-!
# Byte and stream queries of the real phase

Placeholders restrict stream calls to hidden names with matching keys. The monitor's query
restriction also controls byte calls by name.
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

variable {C : Committee} {E : Type}

/-- The placeholder map takes the dealt keys on the placeholders to the dealt keys on the fresh
values, when `names` has each term and each pair, the placeholders differ on `names`, and no
placeholder is a key of the seed generation. -/
theorem dealtOf_placeMap (D : Coalition C) {S : Type} (names : Finset (KeyName C))
    (p v : KeyName C → Seed) (x : S × (C.Party → Option (Tsig.Keys C)) × Bool)
    (hp : ∀ n ∈ names, ∀ n' ∈ names, p n = p n' → n = n')
    (hterm : ∀ T, KeyName.term T ∈ names) (hpair : ∀ q, KeyName.pair q ∈ names)
    (hfix : ∀ i k, x.2.1 i = some k → ∀ n ∈ names, (∀ T, p n ≠ k.seed T) ∧
      ∀ j, p n ≠ k.pairKey j) :
    (fun i => (dealtOf D (x, fun T => p (.term T), fun q => p (.pair q)) i).map
        (relabelKeys (placeMap p v names))) =
      dealtOf D (x, fun T => v (.term T), fun q => v (.pair q)) := by
  funext i
  unfold dealtOf
  cases hk : x.2.1 i with
  | none => rfl
  | some k =>
    have hT : (fun T => placeMap p v names (p (.term T))) = fun T => v (.term T) :=
      funext fun T => placeMap_p hp (hterm T)
    have hP : (fun q => placeMap p v names (p (.pair q))) = fun q => v (.pair q) :=
      funext fun q => placeMap_p hp (hpair q)
    simp only [Option.map_some, relabelKeys_hiddenKeys,
      relabelKeys_of_fix _ k (fun T => placeMap_of_ne fun n hn => (hfix i k hk n hn).1 T)
        (fun j => placeMap_of_ne fun n hn => (hfix i k hk n hn).2 j), hT, hP]

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] (aes : Aes) (K : Constants C E)
  (F : MpcFamily C) (keyed : F.KeyCellsFree) (mode : ReshareMode) (sessions : ℕ)

include keyed in
omit [DecidableEq E] in
/-- Under each table `v` of placeholders, each call of the real phase by name stands for a call
with streams linked to the values `v`, because the real phase on the dealt keys of `v` makes only
such calls. -/
private theorem reach_sessionNamedPhase_linked (D : Coalition C) (names : Finset (KeyName C))
    (hterm : ∀ T, KeyName.term T ∈ names) (hpair : ∀ q, KeyName.pair q ∈ names)
    (p v : KeyName C → Seed)
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool)
    (namedMonitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (NamedWorld C (KeyCell C)) Bool)
    (hmonitor : ∀ v : KeyName C → Seed,
      placeMap p v names zeroSeed = zeroSeed → ∀ keys tree outputs,
        simulateQ (namedImpl keyCell v) (namedMonitor keys tree outputs) =
          monitor (fun i => (keys i).map (relabelKeys (placeMap p v names)))
            tree outputs)
    (hmon : ∀ Hid val keys tree outputs,
      Reach (StreamLinked Hid val) (fun _ => True) (monitor keys tree outputs))
    {X : KeyedAux HashSpec F} (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash))
    (x : A.liftStreams.net.State × (C.Party → Option (Tsig.Keys C)) × Bool)
    (hpl : Placeholders x.2.1 p) :
    Reach (fun t => StreamLinked (fun n => Hidden D n ∧
        LiveName D (committed x.2.2 (dealtOf D (x, fun T => v (.term T), fun q => v (.pair q)))) n)
      (privVal ⟨fun _ _ => zeroSeed, fun T => v (.term T), fun q => v (.pair q)⟩)
      (namedQuery keyCell v t)) (fun _ => True)
      (sessionNamedPhase aes D names p K F mode sessions
        namedMonitor A x.1 (dealtOf D (x, fun T => p (.term T), fun q => p (.pair q))) x.2.2) := by
  have hagree := keysAgree_dealt D (x, fun T => v (.term T), fun q => v (.pair q))
    (fun _ _ => zeroSeed)
  have hzero : placeMap p v names zeroSeed = zeroSeed :=
    placeMap_of_ne fun n _ => hpl.2.1 n
  have hkeys := dealtOf_placeMap D names p v x
    (fun n _ n' _ h => hpl.1 h) hterm hpair
    (fun i k hk n _ => hpl.2.2 i k hk n)
  set x' : A.liftStreams.net.State × (C.Party → Option (Tsig.Keys C)) × Bool :=
    (x.1, dealtOf D (x, fun T => v (.term T), fun q => v (.pair q)), x.2.2)
  have hmain : Reach (StreamLinked (fun n => Hidden D n ∧
      LiveName D (committed x.2.2 (dealtOf D (x, fun T => v (.term T), fun q => v (.pair q)))) n)
      (privVal ⟨fun _ _ => zeroSeed, fun T => v (.term T), fun q => v (.pair q)⟩)) (fun _ => True)
      (sessionMainPhase aes K F mode sessions D monitor A x') :=
    reach_simulateQ_run MainOk _ (fun t ht s =>
      mpcImpl_streamLinked aes F keyed mode sessions D _ _ _
        (localParties_ok aes D _ _ (callsOk_streamLinked aes D _ _) K F keyed mode _
          (keysAgree_live hagree)) monitor (hmon _ _) A t ht s)
      _ (reach_liftStreams_main A) _
  rw [sessionMainPhase_eq_named aes D _ p K F mode sessions monitor namedMonitor A v
    (hmonitor v hzero) x' _ hkeys] at hmain
  exact reach_of_simulateQ_namedImpl keyCell v _
    (reach_mono (fun _ h => h) (fun _ _ => trivial) _ (reach_of_map _ _ hmain))

include keyed in
omit [DecidableEq E] in
/-- Under the committee bound, each stream call of the real phase on placeholders uses a hidden
name and the key of that name. -/
private theorem reach_namedStreamIn_sessionNamedPhase (hn : C.n ≤ 32) (D : Coalition C)
    (names : Finset (KeyName C)) (hterm : ∀ T, KeyName.term T ∈ names)
    (hpair : ∀ q, KeyName.pair q ∈ names) (p : KeyName C → Seed)
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool)
    (namedMonitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (NamedWorld C (KeyCell C)) Bool)
    (hmonitor : ∀ v : KeyName C → Seed,
      placeMap p v names zeroSeed = zeroSeed → ∀ keys tree outputs,
        simulateQ (namedImpl keyCell v) (namedMonitor keys tree outputs) =
          monitor (fun i => (keys i).map (relabelKeys (placeMap p v names)))
            tree outputs)
    (hmon : ∀ Hid val keys tree outputs,
      Reach (StreamLinked Hid val) (fun _ => True) (monitor keys tree outputs))
    {X : KeyedAux HashSpec F} (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash))
    (x : A.liftStreams.net.State × (C.Party → Option (Tsig.Keys C)) × Bool)
    (hpl : Placeholders x.2.1 p) :
    Reach (NamedStreamIn D) (fun _ => True)
      (sessionNamedPhase aes D names p K F mode sessions
        namedMonitor A x.1 (dealtOf D (x, fun T => p (.term T), fun q => p (.pair q))) x.2.2) := by
  obtain ⟨v1, v2, h1, h2, hdisj⟩ := exists_two_placeholders hn x.2.1
  have hval : ∀ (v : KeyName C → Seed) m, Hidden D m →
      privVal ⟨fun _ _ => zeroSeed, fun T => v (.term T), fun q => v (.pair q)⟩ m = v m := by
    intro v m hm
    rcases m with _ | T | q
    exacts [hm.elim, rfl, rfl]
  have hr := fun v => reach_sessionNamedPhase_linked aes K F keyed mode sessions D names hterm hpair p v
    monitor namedMonitor hmonitor hmon A x hpl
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
    exact ⟨hh, h1.1 e1⟩
  · trivial

include keyed in
omit [Fintype E] [DecidableEq E] in
/-- **The honest programs of the real phase by name make no byte call by name at a stream cell**,
for each table of placeholders `p` on `names` and each table `v` whose values are no key of the
seed generation. The real programs on the keys after `p n ↦ v n` stay off the stream cells of
`v`. -/
private theorem localParties_namedByteSome (D : Coalition C) {S : Type} (names : Finset (KeyName C))
    (p v : KeyName C → Seed) (x : S × (C.Party → Option (Tsig.Keys C)) × Bool)
    (hp : ∀ n ∈ names, ∀ n' ∈ names, p n = p n' → n = n')
    (hterm : ∀ T, KeyName.term T ∈ names) (hpair : ∀ q, KeyName.pair q ∈ names)
    (hfix : ∀ i k, x.2.1 i = some k → ∀ n ∈ names, (∀ T, p n ≠ k.seed T) ∧
      ∀ j, p n ≠ k.pairKey j)
    (hv : ∀ i k, x.2.1 i = some k → ∀ m, (∀ T, v m ≠ k.seed T) ∧ ∀ j, v m ≠ k.pairKey j) :
    ProgramOk D (NamedByteSome (Q := KeyCell C))
      (localSessionParties fun session i => sessionParty F (namedHash aes D p names) K mode
        session i (committed x.2.2 (dealtOf D (x, fun T => p (.term T), fun q => p (.pair q))) i)) := by
  intro session tree
  have hk := committed_dealtOf_placeMap D names p v x (fun T => v (.term T)) (fun q => v (.pair q))
    hp hterm hpair (fun _ => rfl) (fun _ => rfl) hfix
  have hR := localParties_ok aes D (AvoidCells v) _ (callsOk_avoidCells aes D v) K F keyed mode
    (fun i => (committed x.2.2 (dealtOf D (x, fun T => p (.term T), fun q => p (.pair q))) i).map
      (relabelKeys (placeMap p v names)))
    (fun i k hi hik => ctxOk_dealt_avoid D x v hv i k hi ((congrFun hk i).symm.trans hik))
    session tree
  rw [← localParties_namedHash (aes := aes) (D := D) (p := p) (names := names) (K := K)
    (F := F) (mode := mode) (v := v)] at hR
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

variable {F} in
/-- A simulation whose answer to each call reaches with `P` reaches with `P`. -/
private theorem reach_simulateQ_of_impl {ι κ : Type} {spec : OracleSpec ι} {spec' : OracleSpec κ}
    {P : κ → Prop} (impl : QueryImpl spec (OracleComp spec'))
    (h : ∀ t, Reach P (fun _ => True) (impl t)) {α : Type} (oa : OracleComp spec α) :
    Reach P (fun _ => True) (simulateQ impl oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact reach_pure trivial
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map]
    exact reach_bind _ _ (h t) fun u _ => ih u

variable {F} in
/-- A name of a placeholder is a name of `names`. -/
private theorem placeName_mem {p : KeyName C → Seed} {names : Finset (KeyName C)} {k : Seed}
    {n : KeyName C} (h : placeName p names k = some n) : n ∈ names := by
  unfold placeName at h
  split_ifs at h with hk
  cases h
  exact (Classical.choose_spec hk).1

variable {F} in
/-- A byte call by name at a byte cell of a name of `names` reaches with `NamedByteIn names`. -/
private theorem reach_namedByteIn_namedBytes {names : Finset (KeyName C)} {n : KeyName C} (hn : n ∈ names)
    (o : KeyCell C) {β : Type} (f : Vector UInt8 32 → β) :
    Reach (NamedByteIn (Q := KeyCell C) names) (fun _ => True) (f <$> namedBytes n (some o)) := by
  unfold namedBytes
  refine reach_map (Q := fun _ => True) _ (reach_map (Q := fun _ => True) _ ?_ fun _ _ => trivial)
    fun _ _ => trivial
  have h := reach_query_bind (spec := NamedWorld C (KeyCell C))
    (Pq := NamedByteIn (Q := KeyCell C) names) (Q := fun _ => True) (.inr (.inr (.inr (n, some o))))
    pure ⟨hn, Option.some_ne_none _⟩ fun _ => reach_pure trivial
  rwa [bind_pure] at h

variable {F} in
/-- A PRF call by name makes only byte calls by name at byte cells of names of `names`. -/
theorem reach_namedByteIn_namedHash_prf (aes : Aes) (D : Coalition C) (names : Finset (KeyName C))
    (p : KeyName C → Seed) (seed : Seed) x :
    Reach (NamedByteIn (Q := KeyCell C) names) (fun _ => True)
      ((namedHash aes D p names).prf seed x) := by
  unfold namedHash
  dsimp only
  split
  · exact reach_namedByteIn_namedBytes (placeName_mem ‹_›) _ _
  · exact reach_namedByteIn_liftNamed names _

variable {F} in
/-- A mask call by name makes only byte calls by name at byte cells of names of `names`. -/
private theorem reach_namedByteIn_namedHash_mask (aes : Aes) (D : Coalition C) (names : Finset (KeyName C))
    (p : KeyName C → Seed) (key : Seed) x message J :
    Reach (NamedByteIn (Q := KeyCell C) names) (fun _ => True)
      ((namedHash aes D p names).mask key x message J) := by
  unfold namedHash
  dsimp only
  split
  · exact reach_namedByteIn_namedBytes (placeName_mem ‹_›) _ _
  · exact reach_namedByteIn_liftNamed names _

variable {F} in
/-- The answer of `Aux` by name makes only byte calls by name at byte cells of names of `names`. -/
theorem reach_namedByteIn_namedAnswer (aes : Aes) (D : Coalition C) (names : Finset (KeyName C))
    (p : KeyName C → Seed) (X : KeyedAux HashSpec F) (held : SessionHeld F) (state : X.State)
    (x : X.Query) :
    Reach (NamedByteIn (Q := KeyCell C) names) (fun _ => True)
      (namedAnswer aes D names p X held state x) := by
  unfold namedAnswer
  refine reach_simulateQ_of_impl _ (fun t => ?_) _
  unfold namedKeyImpl
  rcases t with t | ⟨i, T, x⟩ | ⟨i, j, x, message, J⟩
  · exact reach_namedByteIn_liftNamed names _
  · dsimp only
    split
    · exact reach_namedByteIn_namedHash_prf aes D names p _ _
    · exact reach_pure trivial
  · dsimp only
    split
    · exact reach_namedByteIn_namedHash_mask aes D names p _ _ _ _
    · exact reach_pure trivial

omit [Fintype E] [DecidableEq E] in
/-- The real phase preserves the byte query restriction of its honest programs and monitor. Each
byte call by name uses an allowed name and avoids stream cells. -/
private theorem reach_namedByteIn_sessionNamedPhase (D : Coalition C) (names : Finset (KeyName C))
    (p : KeyName C → Seed)
    (namedMonitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (NamedWorld C (KeyCell C)) Bool)
    (hmon : ∀ keys tree outputs,
      Reach (NamedByteIn (Q := KeyCell C) names) (fun _ => True) (namedMonitor keys tree outputs))
    {X : KeyedAux HashSpec F} (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash))
    (state : A.liftStreams.net.State) (keys : C.Party → Option (Tsig.Keys C)) (ok : Bool)
    (hprog : ProgramOk D (NamedByteIn (Q := KeyCell C) names)
      (localSessionParties fun session i => sessionParty F (namedHash aes D p names) K mode
        session i (committed ok keys i))) :
    Reach (NamedByteIn (Q := KeyCell C) names) (fun _ => True)
      (sessionNamedPhase aes D names p K F mode sessions namedMonitor A state keys
        ok) := by
  unfold sessionNamedPhase
  exact reach_simulateQ_run _ _ (fun t ht s =>
    AnySpec.mpcImpl_reach (namedHash aes D p names) F mode sessions _ _ hprog
      hmon (reach_namedByteIn_genVote aes D p names)
      (A.liftStreams.withNamed (namedAnswer aes D names p X))
      (fun _ _ => reach_namedByteIn_liftNamed names _)
      (fun held state x => reach_namedByteIn_namedAnswer aes D names p X held state x) t ht s)
    _ (reach_withNamed_main names _ _) _

include keyed in
omit [DecidableEq E] in
/-- Under the committee bound, the real phase on all names satisfies the named-call restriction
if its monitor's byte calls by name avoid stream cells. -/
theorem reach_namedIn_univ_sessionNamedPhase (hn : C.n ≤ 32) (D : Coalition C)
    (p : KeyName C → Seed)
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool)
    (namedMonitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (NamedWorld C (KeyCell C)) Bool)
    (hmonitor : ∀ v : KeyName C → Seed,
      placeMap p v Finset.univ zeroSeed = zeroSeed → ∀ keys tree outputs,
        simulateQ (namedImpl keyCell v) (namedMonitor keys tree outputs) =
          monitor (fun i => (keys i).map (relabelKeys (placeMap p v Finset.univ))) tree outputs)
    (hmon : ∀ Hid val keys tree outputs,
      Reach (StreamLinked Hid val) (fun _ => True) (monitor keys tree outputs))
    (hmonByte : ∀ keys tree outputs, Reach (NamedByteIn (Q := KeyCell C) Finset.univ)
      (fun _ => True) (namedMonitor keys tree outputs))
    {X : KeyedAux HashSpec F} (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash))
    (x : A.liftStreams.net.State × (C.Party → Option (Tsig.Keys C)) × Bool)
    (hpl : Placeholders x.2.1 p) :
    Reach (NamedIn Finset.univ) (fun _ => True)
      (sessionNamedPhase aes D Finset.univ p K F mode sessions namedMonitor A x.1
        (dealtOf D (x, fun T => p (.term T), fun q => p (.pair q))) x.2.2) := by
  obtain ⟨v, -, hv, -, -⟩ := exists_two_placeholders hn x.2.1
  have hprog := AnySpec.programOk_mono (fun t (ht : NamedByteSome t) => (show
    NamedByteIn (Q := KeyCell C) Finset.univ t by
      rcases t with n | (t | y) | (y | y)
      · trivial
      · trivial
      · trivial
      · trivial
      · exact ⟨Finset.mem_univ _, ht⟩))
    (localParties_namedByteSome aes K F keyed mode D Finset.univ p v x
      (fun n _ n' _ h => hpl.1 h) (fun _ => Finset.mem_univ _) (fun _ => Finset.mem_univ _)
      (fun i k hk n _ => hpl.2.2 i k hk n) (fun i k hk m => hv.2.2 i k hk m))
  refine reach_mono (fun t ht => ?_) (fun _ _ => trivial) _ (reach_and _
    (reach_namedStreamIn_sessionNamedPhase aes K F keyed mode sessions hn D Finset.univ
      (fun _ => Finset.mem_univ _) (fun _ => Finset.mem_univ _) p monitor namedMonitor hmonitor hmon
      A x hpl)
    (reach_namedByteIn_sessionNamedPhase aes K F mode sessions D _ p namedMonitor
      hmonByte A x.1 _ x.2.2 hprog))
  rcases t with n | (t | y) | (y | y)
  · trivial
  · trivial
  · exact ht.1.elim
  · exact ⟨Finset.mem_univ _, ht.1.2⟩
  · exact ht.2

end ThresholdLeanXmss.Mpc
