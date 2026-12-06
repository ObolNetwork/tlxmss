module

public import ThresholdLeanXmssDkg.Proofs.Mpc.HiddenKeys.SeedHideLog

/-!
# The guess run and the hit run over a fresh table in the world of `streamAccepts`

The guess run of a seed phase is at most the acceptance of the seed phase with the log, followed by
`logRest` (`guessRun_le_logRest`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E : Type} (aes : Aes) (Th : HashInput → HashOutput)

/-- **Seed phase log condition**. After seed generation, the log lists exactly the stream cells
with answers in the byte world. -/
def SeedPhaseLogged (D : Coalition C) (net : NetAdversary HashSpec C E) : Prop :=
  ∀ z ∈ support ((simulateQ (byteKeyImpl aes) (seedPhase (hiddenHash (romHash C aes) D) D
      (liftNet (logNet net)))).run (KeyState.init (baseCache Th))),
    ∀ k, z.2.hash (streamCell (C := C) k) ≠ none ↔ streamCell (C := C) k ∈ z.1.1.2

/-- **Logged continuation**. If the key condition holds and the log misses every hidden stream
cell, return the byte-world hit flag. Otherwise return true. -/
def logRest {S β : Type}
    (f : S × (C.Party → Option (Tsig.Keys C)) × Bool → OracleComp (unifSpec + StreamWorld HashSpec C) β)
    (Hid : S × (C.Party → Option (Tsig.Keys C)) × Bool → KeyName C → Prop)
    (valOf : S × (C.Party → Option (Tsig.Keys C)) × Bool → KeyName C → Seed)
    (G : S × (C.Party → Option (Tsig.Keys C)) × Bool → Prop)
    (z : (S × List HashInput) × (C.Party → Option (Tsig.Keys C)) × Bool) :
    OracleComp (unifSpec + StreamWorld HashSpec C) Bool :=
  if G (z.1.1, z.2) ∧ ∀ n, Hid (z.1.1, z.2) n →
      streamCell (C := C) (valOf (z.1.1, z.2) n) ∉ z.1.2 then
    (·.2) <$> (simulateQ (byteFlagImpl aes (Hid (z.1.1, z.2)) (valOf (z.1.1, z.2)))
      (f (z.1.1, z.2))).run false
  else pure true

/-- The logged continuation uses the byte oracle without making a stream query. -/
theorem reach_logRest {S β : Type}
    (f : S × (C.Party → Option (Tsig.Keys C)) × Bool → OracleComp (unifSpec + StreamWorld HashSpec C) β)
    (Hid : S × (C.Party → Option (Tsig.Keys C)) × Bool → KeyName C → Prop)
    (valOf : S × (C.Party → Option (Tsig.Keys C)) × Bool → KeyName C → Seed)
    (G : S × (C.Party → Option (Tsig.Keys C)) × Bool → Prop)
    (z : (S × List HashInput) × (C.Party → Option (Tsig.Keys C)) × Bool) :
    Reach NoStreamQuery (fun _ => True) (logRest aes f Hid valOf G z) := by
  unfold logRest
  split_ifs
  · exact reach_map _ (reach_byteFlagImpl aes _ _ _ false) fun _ _ => trivial
  · exact reach_pure trivial

/-- **`streamAccepts` of a game with no stream call** is its acceptance in the byte world. -/
theorem streamAccepts_eq_byte (cache : HashSpec.QueryCache)
    (game : OracleComp (unifSpec + StreamWorld HashSpec C) Bool)
    (h : Reach NoStreamQuery (fun _ => True) game) :
    streamAccepts cache game =
      (Pr{let b ← (simulateQ (byteKeyImpl aes) game).run' (KeyState.init cache)}[b = true]).toReal := by
  rw [streamAccepts_eq_world]
  congr 1
  have e := run_byteKeyImpl_noStream aes game h (KeyState.init cache) ∅
  have e1 : Pr{let b ← (simulateQ worldImpl game).run' (cache, ∅)}[b = true] =
      Pr{let z ← (fun z => (z.1, z.2.1)) <$> (simulateQ worldImpl game).run (cache, ∅)}[z.1 = true] := by
    rw [prEvent_map, StateT.run'_eq, prEvent_map]
  have e2 : Pr{let b ← (simulateQ (byteKeyImpl aes) game).run' (KeyState.init cache)}[b = true] =
      Pr{let z ← ((fun z => (z.1, z.2.hash)) <$> (simulateQ (byteKeyImpl aes) game).run
        (KeyState.init cache))}[z.1 = true] := by
    rw [prEvent_map, StateT.run'_eq, prEvent_map]
  rw [e1, e2, e]
  rfl

/-- The flag of the byte world as calls is the ghost flag of the world with the ghost flag. -/
private theorem prEvent_byteFlag_eq_hit (Hid : KeyName C → Prop) (val : KeyName C → Seed) {β : Type}
    (oa : OracleComp (unifSpec + StreamWorld HashSpec C) β) (s : KeyState C) :
    Pr{let w ← ((simulateQ (byteKeyImpl aes) ((simulateQ (byteFlagImpl aes Hid val) oa).run false)).run
        s)}[w.1.2 = true] =
      Pr{let w ← (simulateQ (hitImpl aes Hid val) oa).run (s, false)}[w.2.2 = true] := by
  have h1 := congrArg (fun m => Pr{let t ← m}[t.2.1 = true])
    (run_byteFlagImpl aes Hid val oa s s rfl false)
  simp only [prEvent_map] at h1
  exact h1

/-- For a phase without stream calls, a log that accounts for answered stream cells lets the
logged continuation bound the guess probability. -/
private theorem guessRun_le_logRest_of {S β : Type}
    (mx' : OracleComp (unifSpec + StreamWorld HashSpec C)
      ((S × List HashInput) × (C.Party → Option (Tsig.Keys C)) × Bool)) (s0 : KeyState C)
    (hlog : ∀ z ∈ support ((simulateQ (byteKeyImpl aes) mx').run s0),
      ∀ k, z.2.hash (streamCell (C := C) k) ≠ none → streamCell (C := C) k ∈ z.1.1.2)
    (f : S × (C.Party → Option (Tsig.Keys C)) × Bool → OracleComp (unifSpec + StreamWorld HashSpec C) β)
    (Hid : S × (C.Party → Option (Tsig.Keys C)) × Bool → KeyName C → Prop)
    (valOf : S × (C.Party → Option (Tsig.Keys C)) × Bool → KeyName C → Seed)
    (G : S × (C.Party → Option (Tsig.Keys C)) × Bool → Prop) :
    Pr{let b ← (guessRun aes (Prod.map Prod.fst id <$> mx') f Hid valOf G s0)}[b = true] ≤
      Pr{let b ← ((simulateQ (byteKeyImpl aes) (mx' >>= logRest aes f Hid valOf G)).run' s0)}[
        b = true] := by
  unfold guessRun
  rw [simulateQ_map, StateT.run_map, bind_map_left, simulateQ_bind, StateT.run'_eq,
    StateT.run_bind]
  conv_rhs => rw [map_bind]
  refine prEvent_bind_mono_of_forall_le_of_support (m := ProbComp) _ _ _ _ _ fun z hz => ?_
  unfold logRest
  by_cases hc : G (z.1.1.1, z.1.2) ∧ ∀ n, Hid (z.1.1.1, z.1.2) n →
      streamCell (C := C) (valOf (z.1.1.1, z.1.2) n) ∉ z.1.1.2
  · have hnc : ∀ n, Hid (z.1.1.1, z.1.2) n →
        z.2.hash (streamCell (C := C) (valOf (z.1.1.1, z.1.2) n)) = none := fun n hn => by
      by_contra h
      exact hc.2 n hn (hlog z hz _ h)
    rw [ite_eq_left ⟨hc.1, hnc⟩, ite_eq_left hc, prEvent_map, simulateQ_map, StateT.run_map,
      Functor.map_map, prEvent_map]
    exact le_of_eq (prEvent_byteFlag_eq_hit aes _ _ _ _).symm
  · rw [ite_eq_right hc]
    simp

/-- If the seed phase log accounts for its answered stream cells, acceptance with the logged
continuation bounds the seed phase guess probability. -/
theorem guessRun_le_logRest (D : Coalition C) (net : NetAdversary HashSpec C E)
    (hlog : SeedPhaseLogged aes Th D net) {β : Type}
    (f : net.State × (C.Party → Option (Tsig.Keys C)) × Bool →
      OracleComp (unifSpec + StreamWorld HashSpec C) β)
    (Hid : net.State × (C.Party → Option (Tsig.Keys C)) × Bool → KeyName C → Prop)
    (valOf : net.State × (C.Party → Option (Tsig.Keys C)) × Bool → KeyName C → Seed)
    (G : net.State × (C.Party → Option (Tsig.Keys C)) × Bool → Prop) :
    (Pr{let b ← (guessRun aes (seedPhase (hiddenHash (romHash C aes) D) D (liftNet net)) f Hid valOf G
        (KeyState.init (baseCache Th)))}[b = true]).toReal ≤
      streamAccepts (baseCache Th) (seedPhase (hiddenHash (romHash C aes) D) D (liftNet (logNet net)) >>=
        logRest aes f Hid valOf G) := by
  have hr : Reach NoStreamQuery (fun _ => True) (seedPhase (hiddenHash (romHash C aes) D) D
      (liftNet (logNet net)) >>= logRest aes f Hid valOf G) :=
    reach_bind _ _ (seedPhase_noStream aes D _
      (reach_liftStreams_of (fun _ => trivial) (fun _ => trivial) _)
      fun _ _ => reach_liftStreams_of (fun _ => trivial) (fun _ => trivial) _)
      fun z _ => reach_logRest aes f Hid valOf G z
  rw [streamAccepts_eq_byte aes _ _ hr, ← seedPhase_logNet (hiddenHash (romHash C aes) D) D net]
  exact ENNReal.toReal_mono (prEvent_ne_top _)
    (guessRun_le_logRest_of aes (seedPhase (hiddenHash (romHash C aes) D) D (liftNet (logNet net)))
      (KeyState.init (baseCache Th)) (fun z hz k h => (hlog z hz k).1 h) f Hid valOf G)

/-- For distinct names, independent uniform seeds coincide with probability at most the
reciprocal of the seed space size. -/
private theorem prEvent_freshNames_eq_pair_le {a b : KeyName C} (hab : a ≠ b) :
    Pr{let v ← freshNames (C := C)}[v a = v b] ≤ (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  have param : ∀ b : KeyName C, b ≠ .parameter →
      Pr{let v ← freshNames (C := C)}[v .parameter = v b] ≤ (2 ^ 256 : ℝ≥0∞)⁻¹ := by
    intro b hb
    unfold freshNames
    refine prEvent_bind_le_of_forall_le _ _ _ fun priv => ?_
    rw [bind_pure_comp, prEvent_map]
    rcases b with _ | T | q
    · exact absurd rfl hb
    · exact prEvent_seedLaw_eq_le (priv.term T)
    · exact prEvent_seedLaw_eq_le (priv.pair q)
  rcases a with _ | T | q
  · exact param b hab.symm
  · rcases b with _ | T' | q'
    · rw [show (fun v : KeyName C → Seed => v (.term T) = v .parameter) =
          fun v => v .parameter = v (.term T) from funext fun v => propext eq_comm]
      exact param _ (by simp)
    all_goals
      unfold freshNames
      rw [(EvalDistEq.bind_bind_swap (samplePriv (C := C)) seedLaw _).prEvent_eq]
      refine prEvent_bind_le_of_forall_le _ _ _ fun s => ?_
      rw [bind_pure_comp, prEvent_map]
      exact prEvent_privVal_eq_le (List.mem_toFinset.1 (term_mem_hiddenNames T)) hab
  · rcases b with _ | T' | q'
    · rw [show (fun v : KeyName C → Seed => v (.pair q) = v .parameter) =
          fun v => v .parameter = v (.pair q) from funext fun v => propext eq_comm]
      exact param _ (by simp)
    all_goals
      unfold freshNames
      rw [(EvalDistEq.bind_bind_swap (samplePriv (C := C)) seedLaw _).prEvent_eq]
      refine prEvent_bind_le_of_forall_le _ _ _ fun s => ?_
      rw [bind_pure_comp, prEvent_map]
      have h := prEvent_privVal_eq_le (List.mem_toFinset.1 (pair_mem_hiddenNames q)) hab
      exact h

/-- A union bound over unordered pairs of names bounds the collision probability by their number
divided by the size of the seed space. -/
private theorem prEvent_freshNames_collide_le :
    Pr{let v ← freshNames (C := C)}[¬ ∀ m ∈ (Finset.univ : Finset (KeyName C)),
      ∀ m' ∈ (Finset.univ : Finset (KeyName C)), v m = v m' → m = m'] ≤
      ((hitNames C).choose 2 : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  set L : List (KeyName C) := .parameter :: hiddenNames (C := C)
  have hmem : ∀ m : KeyName C, m ∈ L := fun m => by
    rcases m with _ | T | q
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_toFinset.1 (term_mem_hiddenNames T))
    · exact List.mem_cons_of_mem _ (List.mem_toFinset.1 (pair_mem_hiddenNames q))
  have hnd : L.Nodup := by
    refine List.nodup_cons.2 ⟨fun h => ?_, hiddenNames_nodup⟩
    simp [hiddenNames] at h
  have hlen : L.length ≤ hitNames C := by
    simp only [L, List.length_cons, hitNames]
    exact Nat.add_le_add_right length_hiddenNames_le 1
  calc Pr{let v ← freshNames (C := C)}[¬ ∀ m ∈ (Finset.univ : Finset (KeyName C)),
        ∀ m' ∈ (Finset.univ : Finset (KeyName C)), v m = v m' → m = m']
      ≤ Pr{let v ← freshNames (C := C)}[¬ (L.map v).Nodup] :=
        prEvent_mono _ _ _ fun v h hn => h fun m _ m' _ e =>
          List.inj_on_of_nodup_map hn (hmem m) (hmem m') e
    _ ≤ (L.length.choose 2 : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ :=
        prEvent_not_nodup_map_le (freshNames (C := C)) (fun v n => v n) _ L hnd
          fun a _ b _ hab => prEvent_freshNames_eq_pair_le hab
    _ ≤ ((hitNames C).choose 2 : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
        gcongr

/-- The terms and the pairs of the fresh table have the law of `sampleSeeds` and `samplePairKeys`. -/
private theorem prEvent_freshNames_bind {β : Type} (φ : (C.Term → Seed) → (C.Pair → Seed) → ProbComp β)
    (p : β → Prop) :
    Pr{let b ← (freshNames (C := C) >>= fun v => φ (fun T => v (.term T)) (fun q => v (.pair q)))}[
        p b] =
      Pr{let b ← (sampleSeeds (C := C) >>= fun t => samplePairKeys (C := C) >>= fun pr => φ t pr)}[
        p b] := by
  unfold freshNames samplePriv
  simp only [bind_assoc, pure_bind, bind_map_left]
  exact ((EvalDistEq.bind_const _ _).trans (EvalDistEq.bind_right _ fun t =>
    EvalDistEq.bind_right _ fun pr => EvalDistEq.bind_const _ _)).prEvent_eq _

private theorem prEvent_bind_le_add_of_support {m : Type → Type} [Monad m] [LawfulMonad m]
    [MonadAttach m] [WeaklyLawfulMonadAttach m] [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    {α β γ δ : Type} (mx : m α)
    (f : α → m β) (g : α → m γ) (e : m δ) (p : β → Prop) (q : γ → Prop) (r : δ → Prop)
    (hc : Pr{let y ← (mx >>= fun _ => e)}[r y] = Pr{let y ← e}[r y])
    (h : ∀ a ∈ support mx, Pr{let y ← f a}[p y] ≤ Pr{let y ← g a}[q y] + Pr{let y ← e}[r y]) :
    Pr{let y ← mx >>= f}[p y] ≤ Pr{let y ← mx >>= g}[q y] + Pr{let y ← e}[r y] := by
  rw [bind_eq_attach_bind mx f, bind_eq_attach_bind mx g]
  rw [bind_eq_attach_bind mx] at hc
  rw [← hc]
  exact prEvent_bind_le_add_of_forall_le _ _ _ _ p q r fun a => hc ▸ h a.1 a.2

/-- The keys of a result of a seed phase with the values of the table `v` at the hidden entries
of the honest keys. -/
def tableKeys {S : Type} (D : Coalition C) (v : KeyName C → Seed)
    (x : S × (C.Party → Option (Tsig.Keys C)) × Bool) : S × (C.Party → Option (Tsig.Keys C)) × Bool :=
  (x.1, fun i => (x.2.1 i).map (hiddenKeys D (fun T => v (.term T)) (fun q => v (.pair q)) i), x.2.2)

/-- If injective tables give the agreed values and the named phase bounds hits on the fresh
keys, its hit probability plus the table collision probability bounds resampled acceptance. -/
theorem resampled_le_freshHitRun_of {S β γ : Type} (D : Coalition C)
    (mx' : OracleComp (unifSpec + StreamWorld HashSpec C)
      ((S × List HashInput) × (C.Party → Option (Tsig.Keys C)) × Bool)) (s0 : KeyState C)
    (hlog : ∀ z ∈ support ((simulateQ (byteKeyImpl aes) mx').run s0),
      ∀ k, streamCell (C := C) k ∈ z.1.1.2 → z.2.hash (streamCell (C := C) k) ≠ none)
    (f : S × (C.Party → Option (Tsig.Keys C)) × Bool → OracleComp (unifSpec + StreamWorld HashSpec C) β)
    (Hid : S × (C.Party → Option (Tsig.Keys C)) × Bool → KeyName C → Prop)
    (valOf : S × (C.Party → Option (Tsig.Keys C)) × Bool → KeyName C → Seed)
    (G : S × (C.Party → Option (Tsig.Keys C)) × Bool → Prop)
    (g : S × (C.Party → Option (Tsig.Keys C)) × Bool → OracleComp (NamedWorld C (KeyCell C)) γ)
    (hG : ∀ x (v : KeyName C → Seed), (∀ m ∈ (Finset.univ : Finset (KeyName C)),
      ∀ m' ∈ (Finset.univ : Finset (KeyName C)), v m = v m' → m = m') →
      G (tableKeys D v x) ∧ ∀ n, Hid (tableKeys D v x) n → valOf (tableKeys D v x) n = v n)
    (hfg : ∀ x (v : KeyName C → Seed), (∀ m ∈ (Finset.univ : Finset (KeyName C)),
      ∀ m' ∈ (Finset.univ : Finset (KeyName C)), v m = v m' → m = m') → ∀ s : KeyState C,
      Pr{let w ← (simulateQ (hitImpl aes (Hid (tableKeys D v x)) (valOf (tableKeys D v x)))
          (f (tableKeys D v x))).run (s, false)}[w.2.2 = true] ≤
        Pr{let w ← (simulateQ (hitImpl aes (· ∈ (Finset.univ : Finset (KeyName C))) v)
          (simulateQ (namedImpl keyCell v) (g x))).run (s, false)}[w.2.2 = true]) :
    Pr{let b ← ((simulateQ (byteKeyImpl aes) (resampledPhase D mx' >>= logRest aes f Hid valOf G)).run'
        s0)}[b = true] ≤
      Pr{let b ← freshHitRun aes (Prod.map Prod.fst id <$> mx') g s0}[b = true] +
        ((hitNames C).choose 2 : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  unfold freshHitRun resampledPhase
  simp only [simulateQ_bind, simulateQ_map, StateT.run'_eq, StateT.run_bind, StateT.run_map,
    bind_map_left, simulateQ_byteKeyImpl_liftComp, bind_assoc, pure_bind]
  set Inj : (KeyName C → Seed) → Prop := fun v => ∀ m ∈ (Finset.univ : Finset (KeyName C)),
    ∀ m' ∈ (Finset.univ : Finset (KeyName C)), v m = v m' → m = m'
  conv_lhs => rw [prEvent_map]
  refine le_trans ?_ (add_le_add le_rfl (prEvent_freshNames_collide_le (C := C)))
  refine prEvent_bind_le_add_of_support (m := ProbComp) ((simulateQ (byteKeyImpl aes) mx').run s0) _ _
    (freshNames (C := C)) _ (fun b => b = true) (fun v => ¬ Inj v)
    ((EvalDistEq.bind_const _ _).prEvent_eq _) fun a ha => ?_
  rw [← prEvent_freshNames_bind (C := C) (fun t pr =>
    (simulateQ (byteKeyImpl aes) (logRest aes f Hid valOf G
      (a.1.1, fun i => Option.map (hiddenKeys D t pr i) (a.1.2.1 i), a.1.2.2))).run a.2)]
  have hpure : Pr{let v ← freshNames (C := C)}[¬ Inj v] =
      Pr{let v ← (freshNames (C := C) >>= pure)}[¬ Inj v] := by rw [bind_pure]
  rw [hpure]
  refine prEvent_bind_le_add_of_forall_le (m := ProbComp) (freshNames (C := C)) _ _ pure _
    (fun b => b = true) (fun v => ¬ Inj v) fun v => ?_
  by_cases hv : ∀ m ∈ (Finset.univ : Finset (KeyName C)),
      ∀ m' ∈ (Finset.univ : Finset (KeyName C)), v m = v m' → m = m'
  · obtain ⟨hGv, hval⟩ := hG (a.1.1.1, a.1.2) v hv
    rw [ite_eq_left hv]
    by_cases hc : ∀ m ∈ (Finset.univ : Finset (KeyName C)),
        a.2.hash (streamCell (C := C) (v m)) = none
    · rw [ite_eq_left hc]
      have hcond : G (tableKeys D v (a.1.1.1, a.1.2)) ∧ ∀ n, Hid (tableKeys D v (a.1.1.1, a.1.2)) n →
          streamCell (C := C) (valOf (tableKeys D v (a.1.1.1, a.1.2)) n) ∉ a.1.1.2 :=
        ⟨hGv, fun n hn hin => hlog a ha _ hin (by rw [hval n hn]; exact hc n (Finset.mem_univ n))⟩
      rw [show logRest aes f Hid valOf G (a.1.1, fun i => Option.map (hiddenKeys D
          (fun T => v (.term T)) (fun q => v (.pair q)) i) (a.1.2.1 i), a.1.2.2) =
          (·.2) <$> (simulateQ (byteFlagImpl aes (Hid (tableKeys D v (a.1.1.1, a.1.2)))
            (valOf (tableKeys D v (a.1.1.1, a.1.2)))) (f (tableKeys D v (a.1.1.1, a.1.2)))).run false
          from ite_eq_left hcond]
      rw [simulateQ_map, StateT.run_map, prEvent_map]
      refine le_trans ?_ le_self_add
      rw [prEvent_map]
      exact le_trans (le_of_eq (prEvent_byteFlag_eq_hit aes _ _ _ _)) (hfg (a.1.1.1, a.1.2) v hv a.2)
    · rw [ite_eq_right hc]
      refine le_trans (prEvent_le_one _) ?_
      simp
  · refine le_trans (prEvent_le_one _) ?_
    have hv' : ¬ Inj v := hv
    simp [hv']

end ThresholdLeanXmss.Mpc
