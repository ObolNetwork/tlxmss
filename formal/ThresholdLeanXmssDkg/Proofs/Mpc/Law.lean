module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.Game
public import ThresholdLeanXmssDkg.Proofs.Mpc.NoUse

/-!
# Equal laws in each context

`LawEq good oa ob` states that `oa` and `ob` have one law in each context, from each world that
`good` allows.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.Hash.Keccak (lanesBytes)
open OracleComp OracleSpec ENNReal
attribute [local instance] Classical.propDecidable
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS
open EthLib.Cryptography.SufCma (runIn)

variable {C : Committee}

/-! ## The hash calls under a map of monads -/

section Natural

variable {m n : Type → Type} [Monad m] [Monad n] {F : ∀ {α}, m α → n α}

/-- The hash calls `hash` after the map `F`. -/
def mapHash (F : ∀ {α}, m α → n α) (hash : Tsig.Hash C m) : Tsig.Hash C n :=
  ⟨fun x => F (hash.lanes x), fun seed x => F (hash.prf seed x),
    fun key x message J => F (hash.mask key x message J)⟩

/-- A monad homomorphism commutes with evaluation of the threshold PRF. -/
theorem map_F (hF : Cslib.IsMonadHom m n F) (hash : Tsig.Hash C m) (seeds : C.Term → Seed)
    (x : Tsig.Point) : F (Tsig.F hash seeds x) = Tsig.F (mapHash F hash) seeds x := by
  simp only [Tsig.F, hF.map_bind, hF.map_pure, hF.map_listMapM]
  rfl

end Natural

/-! ## The clear evaluation under a simulation -/

section Clear

variable {ι ι' : Type} {hs : OracleSpec ι} {hs' : OracleSpec ι'} {P : Type}

/-- The clear evaluation commutes with a simulation of its oracles. -/
theorem simulateQ_clearFrom (impl : QueryImpl (unifSpec + hs) (OracleComp (unifSpec + hs')))
    (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) (seeds : C.Term → Seed)
    (second : Option (C.Term → Seed)) (p : Program P) (cs : ClearState P) :
    simulateQ impl (p.clearFrom hash seeds second cs) =
      p.clearFrom (mapHash (fun {_} oa => simulateQ impl oa) hash) seeds second cs := by
  have hF := simulateQ_isMonadHom impl
  have hclear : ∀ (cs : ClearState P) (i : Instr P), simulateQ impl (i.clear hash seeds second cs) =
      i.clear (mapHash (fun {_} oa => simulateQ impl oa) hash) seeds second cs := by
    intro cs i
    cases i with
    | input block select =>
      cases second with
      | none =>
        simp only [Instr.clear, simulateQ_bind, simulateQ_pure, simulateQ_list_mapM,
          map_F hF]
      | some seeds' =>
        simp only [Instr.clear, simulateQ_bind, simulateQ_pure, simulateQ_list_mapM,
          map_F hF]
    | «public» step =>
      simp only [Instr.clear, simulateQ_bind, simulateQ_pure]
      rw [QueryImpl.simulateQ_simulateQ_eq_of_apply (fun _ => rfl)]
      rfl
    | _ => simp only [Instr.clear, simulateQ_pure]
  have hstep : ∀ (cs : ClearState P) (i : Instr P),
      simulateQ impl (Instr.clearStep hash seeds second cs i) =
        Instr.clearStep (mapHash (fun {_} oa => simulateQ impl oa) hash) seeds second cs i := by
    intro cs i
    unfold Instr.clearStep
    split_ifs
    · exact simulateQ_pure _ _
    · rw [simulateQ_bind, hclear]
      refine congrArg _ (funext fun r => ?_)
      cases r <;> exact simulateQ_pure _ _
  unfold Program.clearFrom
  rw [hF.map_listFoldlM]
  simp only [hstep]

end Clear

/-! ## Fixed answers -/

section Fixed

variable {κ : Type} {spec : OracleSpec κ}

/-- The value of a computation with the fixed answer `h t` to each query `t`. -/
def evalAt (h : (t : spec.Domain) → spec.Range t) {α : Type} (oa : OracleComp spec α) : α :=
  (simulateQ (fun t => (pure (h t) : Id (spec.Range t))) oa).run

/-- The fixed answer `h t` to each query `t`, in the monad of the computation. -/
def fixImpl (h : (t : spec.Domain) → spec.Range t) : QueryImpl spec (OracleComp spec) :=
  fun t => pure (h t)

/-- Fixed oracle answers preserve a pure result. -/
theorem evalAt_pure (h : (t : spec.Domain) → spec.Range t) {α : Type} (a : α) :
    evalAt h (pure a : OracleComp spec α) = a := by
  simp [evalAt]

/-- Evaluation continues with the fixed answer to the first query. -/
theorem evalAt_query_bind (h : (t : spec.Domain) → spec.Range t) {α : Type} (t : spec.Domain)
    (k : spec.Range t → OracleComp spec α) :
    evalAt h (liftM (OracleSpec.query t) >>= k) = evalAt h (k (h t)) := by
  simp [evalAt]

/-- Simulation with fixed answers returns the deterministic evaluation. -/
theorem simulateQ_fixImpl (h : (t : spec.Domain) → spec.Range t) {α : Type}
    (oa : OracleComp spec α) : simulateQ (fixImpl h) oa = pure (evalAt h oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => rw [simulateQ_pure, evalAt_pure]
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, evalAt_query_bind]
    simp only [fixImpl, pure_bind, ih]

end Fixed

section Settled

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]

/-- A computation on the hash oracles that reads only cached values has the value of the fixed
answers `h`, for answers that agree with the cache. -/
theorem Settled.evalAt {w : World hs C} {α : Type} {oa : OracleComp (unifSpec + StreamWorld hs C) α}
    (hq : AllQueriesSatisfy oa (IsWorldHash hs C))
    (h : (t : (unifSpec + StreamWorld hs C).Domain) → (unifSpec + StreamWorld hs C).Range t)
    (hc : ∀ x v, w.1 x = some v → h (.inr (.inl x)) = v) :
    ∀ {a : α}, Settled w oa a → evalAt h oa = a := by
  induction oa using OracleComp.inductionOn with
  | pure b =>
    intro a hset
    unfold Settled at hset
    rw [simulateQ_pure, StateT.run_pure] at hset
    rw [evalAt_pure]
    exact congrArg Prod.fst ((pure_inj _ _).1 hset)
  | query_bind t k ih =>
    intro a hset
    rw [allQueriesSatisfy_query_bind_iff] at hq
    obtain ⟨p, hp, hk⟩ := run_query_bind_pure hset
    have back : p.2 = w := le_antisymm (run_pure_le _ _ _ hk) (worldImpl_run_pure hp).1
    rcases t with n | x | y
    · exact (hq.1 : False).elim
    · have hmem : p ∈ support ((worldImpl (C := C) (.inr (.inl x))).run w) := by
        rw [hp]; exact mem_support_pure_iff _ _ |>.2 rfl
      obtain ⟨-, hpx⟩ := worldHash_support hmem
      rw [back] at hpx
      rw [evalAt_query_bind, hc x p.1 hpx]
      rw [back] at hk
      exact ih p.1 (hq.2 p.1) hk
    · exact (hq.1 : False).elim

end Settled

/-! ## Equal laws in each context -/

section LawEq

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]

/-- The law of a bind in the proof world, for each decision of equality on the hash inputs. -/
theorem law_bind' {α β : Type} (oa : OracleComp (unifSpec + StreamWorld hs C) α)
    (f : α → OracleComp (unifSpec + StreamWorld hs C) β) (w : World hs C) :
    law (oa >>= f) w = (simulateQ worldImpl oa).run w >>= fun p => law (f p.1) p.2 := by
  simp only [law, StateT.run'_eq, simulateQ_bind, StateT.run_bind, map_bind]

/-- Two continuations with one law after each result give one law after a computation. -/
theorem prEvent_law_bind_congr' {α β : Type} (oa : OracleComp (unifSpec + StreamWorld hs C) α)
    (f g : α → OracleComp (unifSpec + StreamWorld hs C) β) (w : World hs C) (q : β → Prop)
    (h : ∀ a w', Pr{let z ← law (f a) w'}[q z] = Pr{let z ← law (g a) w'}[q z]) :
    Pr{let z ← law (oa >>= f) w}[q z] = Pr{let z ← law (oa >>= g) w}[q z] := by
  rw [law_bind', law_bind', prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  exact tsum_congr fun p => by rw [h p.1 p.2]

/-- Two continuations with one law after each reachable result give one law after a
computation. -/
theorem prEvent_law_bind_congr_support {α β : Type}
    (oa : OracleComp (unifSpec + StreamWorld hs C) α)
    (f g : α → OracleComp (unifSpec + StreamWorld hs C) β) (w : World hs C) (q : β → Prop)
    (h : ∀ p ∈ support ((simulateQ worldImpl oa).run w),
      Pr{let z ← law (f p.1) p.2}[q z] = Pr{let z ← law (g p.1) p.2}[q z]) :
    Pr{let z ← law (oa >>= f) w}[q z] = Pr{let z ← law (oa >>= g) w}[q z] := by
  rw [law_bind', law_bind', prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  refine tsum_congr fun p => ?_
  by_cases hp : p ∈ support ((simulateQ worldImpl oa).run w)
  · rw [h p hp]
  · rw [prEvent_eq_zero_of_not_mem_support _ hp, zero_mul, zero_mul]

/-- **Equality of laws in context**. Every continuation has the same result distribution after
either computation from a world that satisfies `good`. -/
def LawEq (good : World hs C → Prop) {α : Type}
    (oa ob : OracleComp (unifSpec + StreamWorld hs C) α) : Prop :=
  ∀ (β : Type) (k : α → OracleComp (unifSpec + StreamWorld hs C) β) (w : World hs C)
    (q : β → Prop), good w → Pr{let z ← law (oa >>= k) w}[q z] = Pr{let z ← law (ob >>= k) w}[q z]

/-- A computation has the same law as itself in every permitted context. -/
theorem LawEq.refl (good : World hs C → Prop) {α : Type}
    (oa : OracleComp (unifSpec + StreamWorld hs C) α) : LawEq good oa oa :=
  fun _ _ _ _ _ => rfl

/-- Equality of laws in every permitted context is transitive. -/
theorem LawEq.trans {good : World hs C → Prop} {α : Type}
    {oa ob oc : OracleComp (unifSpec + StreamWorld hs C) α} (h : LawEq good oa ob)
    (h' : LawEq good ob oc) : LawEq good oa oc :=
  fun β k w q hw => (h β k w q hw).trans (h' β k w q hw)

/-- Equal computations have equal laws in every permitted context. -/
theorem LawEq.of_eq {good : World hs C → Prop} {α : Type}
    {oa ob : OracleComp (unifSpec + StreamWorld hs C) α} (h : oa = ob) : LawEq good oa ob :=
  h ▸ LawEq.refl good oa

/-- A common continuation preserves equality of laws in every permitted context. -/
theorem LawEq.bind_left {good : World hs C → Prop} {α β : Type}
    {oa ob : OracleComp (unifSpec + StreamWorld hs C) α} (h : LawEq good oa ob)
    (f : α → OracleComp (unifSpec + StreamWorld hs C) β) : LawEq good (oa >>= f) (ob >>= f) := by
  intro γ k w q hw
  rw [bind_assoc, bind_assoc]
  exact h _ _ w q hw

/-- Equal laws in each context are closed under a bind, when the good worlds stay good. -/
theorem LawEq.bind {good : World hs C → Prop} (up : ∀ w w', good w → w ≤ w' → good w')
    {α β : Type} {oa ob : OracleComp (unifSpec + StreamWorld hs C) α}
    {f g : α → OracleComp (unifSpec + StreamWorld hs C) β} (h : LawEq good oa ob)
    (hfg : ∀ a, LawEq good (f a) (g a)) : LawEq good (oa >>= f) (ob >>= g) := by
  intro γ k w q hw
  rw [bind_assoc, bind_assoc, prEvent_law_bind_congr_support oa (fun a => f a >>= k)
    (fun a => g a >>= k) w q fun p hp => hfg p.1 _ k p.2 q (up _ _ hw (run_support_le _ _ _ hp))]
  exact h _ _ w q hw

/-- A read with no use (`prEvent_law_drop_all`). -/
theorem LawEq.drop (good : World hs C → Prop) {α β : Type}
    (oa : OracleComp (unifSpec + StreamWorld hs C) α) (ob : OracleComp (unifSpec + StreamWorld hs C) β) :
    LawEq good (oa >>= fun _ => ob) ob := by
  intro γ k w q _
  rw [bind_assoc]
  exact prEvent_law_drop_all q oa (ob >>= k) w

end LawEq

/-! ## Equal laws of lists and maps -/

section Lists

open ThresholdLeanXmss.Dkg

/-- Each world is good for a law in each context with no condition on the world. -/
theorem allGood : ∀ w w' : World HashSpec C, True → w ≤ w' → True := fun _ _ _ _ => trivial

/-- Two maps of a list with one law at each element have one law in each context. -/
theorem LawEq.mapM {α β : Type} (f g : α → OracleComp (unifSpec + StreamWorld HashSpec C) β) :
    ∀ l : List α, (∀ x ∈ l, LawEq (fun _ => True) (f x) (g x)) →
      LawEq (fun _ => True) (l.mapM f) (l.mapM g)
  | [], _ => LawEq.refl _ _
  | x :: l, h => by
    rw [List.mapM_cons, List.mapM_cons]
    exact LawEq.bind allGood (h x (.head _)) fun _ =>
      LawEq.bind allGood (LawEq.mapM f g l fun y hy => h y (.tail _ hy)) fun _ => LawEq.refl _ _

/-- Two families of computations with one law at each index have one law in each context in
sequence. -/
theorem LawEq.sequenceFin {β : Type} : ∀ {k : ℕ}
    (c c' : Fin k → OracleComp (unifSpec + StreamWorld HashSpec C) β),
    (∀ j, LawEq (fun _ => True) (c j) (c' j)) →
      LawEq (fun _ => True) (OverPermutation.sequenceFin c) (OverPermutation.sequenceFin c')
  | 0, c, c', _ => LawEq.refl _ _
  | k + 1, c, c', h => by
    simp only [OverPermutation.sequenceFin]
    exact LawEq.bind allGood (h 0) fun _ => LawEq.bind allGood
      (LawEq.sequenceFin (fun i : Fin k => c i.succ) (fun i => c' i.succ) fun i => h i.succ)
      fun _ => LawEq.refl _ _

/-- Two computations with one law in each context keep it under a map. -/
theorem LawEq.map {α β : Type} {good : World HashSpec C → Prop}
    {oa ob : OracleComp (unifSpec + StreamWorld HashSpec C) α} (h : LawEq good oa ob) (f : α → β) :
    LawEq good (f <$> oa) (f <$> ob) := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact LawEq.bind_left h _

end Lists

/-! ## The answers of a world -/

section Core

variable (Th : HashInput → HashOutput)

/-- The answers of a world, with a default value at each input that it does not cache. -/
def worldAnswers (w : World HashSpec C) :
    (t : (unifSpec + StreamWorld HashSpec C).Domain) → (unifSpec + StreamWorld HashSpec C).Range t
  | .inl n => (0 : Fin (n + 1))
  | .inr (.inl x) => (w.1 x).getD default
  | .inr (.inr y) => (w.2 y).getD 0

/-- The world answers a cached hash input with its cached value. -/
theorem worldAnswers_hash {w : World HashSpec C} (x : HashInput) (v : HashOutput)
    (h : w.1 x = some v) : worldAnswers w (.inr (.inl x)) = v := by
  simp [worldAnswers, h]

/-- The identity map preserves pure results and sequencing of oracle computations. -/
theorem isMonadHom_id {κ : Type} {spec : OracleSpec κ} :
    Cslib.IsMonadHom (OracleComp spec) (OracleComp spec) (fun {α} (oa : OracleComp spec α) => oa) :=
  Cslib.IsMonadHom.mk' (fun _ => rfl) (fun _ _ => rfl)

/-- Embedding a deterministic result as a pure oracle computation preserves sequencing. -/
theorem isMonadHom_pureId {κ : Type} {spec : OracleSpec κ} :
    Cslib.IsMonadHom Id (OracleComp spec) (fun {α} (x : Id α) => (pure x.run : OracleComp spec α)) :=
  Cslib.IsMonadHom.mk' (fun _ => rfl) (fun x y => by simp)

/-- An extension of the base cache answers each base MPC input with the fixed hash. -/
theorem baseCache_le_apply {c : HashSpec.QueryCache} (hc : baseCache Th ≤ c) {b : HashInput}
    (hb : BaseMpcInput b) : c b = some (Th b) :=
  hc (by simp [baseCache, hb])

end Core

/-! ## The worlds that cache `Th` -/

/-- The worlds that cache `Th` on the inputs of the MPC. -/
def ThCached (Th : HashInput → HashOutput) (w : World HashSpec C) : Prop := baseCache Th ≤ w.1

/-- Extending the world preserves the cached values of the fixed hash. -/
theorem thCached_mono {Th : HashInput → HashOutput} :
    ∀ w w' : World HashSpec C, ThCached Th w → w ≤ w' → ThCached Th w' :=
  fun _ _ hw hle => hw.trans hle.1

/-! ## One program step -/

section Program

variable {Th : HashInput → HashOutput}

/-- Two reads with no use, then a computation whose result is a function of the two reads, has
the law of the two reads and that function, in each context. -/
theorem lawEq_of_reads {good : World HashSpec C → Prop} {α₁ α₂ σ γ : Type}
    (T : OracleComp (unifSpec + StreamWorld HashSpec C) α₁)
    (Cl : OracleComp (unifSpec + StreamWorld HashSpec C) α₂)
    (S : OracleComp (unifSpec + StreamWorld HashSpec C) σ) (f : α₁ → α₂ → σ) (P : σ → γ)
    (reads : ∀ w, good w → ∀ p₁ ∈ support ((simulateQ worldImpl T).run w),
      ∀ p₂ ∈ support ((simulateQ worldImpl Cl).run p₁.2),
        ∀ p₃ ∈ support ((simulateQ worldImpl S).run p₂.2), p₃.1 = f p₁.1 p₂.1) :
    LawEq good (S >>= fun s => pure (P s))
      (T >>= fun t => Cl >>= fun c => pure (P (f t c))) := by
  intro β k w q hw
  have readsLeft : Pr{let z ← law ((S >>= fun s => pure (P s)) >>= k) w}[q z] =
      Pr{let z ← law (T >>= fun _ => Cl >>= fun _ => S >>= fun s => k (P s)) w}[q z] := by
    rw [prEvent_law_drop_all q T, prEvent_law_drop_all q Cl, bind_assoc]
    simp only [pure_bind]
  have readsRight : Pr{let z ← law ((T >>= fun t => Cl >>= fun c => pure (P (f t c))) >>= k) w}[q z] =
      Pr{let z ← law (T >>= fun t => Cl >>= fun c => S >>= fun _ => k (P (f t c))) w}[q z] := by
    simp only [bind_assoc, pure_bind]
    refine prEvent_law_bind_congr' T _ _ w q fun t w₁ => ?_
    refine prEvent_law_bind_congr' Cl _ _ w₁ q fun c w₂ => ?_
    exact (prEvent_law_drop_all q S _ w₂).symm
  rw [readsLeft, readsRight]
  refine prEvent_law_bind_congr_support T _ _ w q fun p₁ h₁ => ?_
  refine prEvent_law_bind_congr_support Cl _ _ p₁.2 q fun p₂ h₂ => ?_
  refine prEvent_law_bind_congr_support S _ _ p₂.2 q fun p₃ h₃ => ?_
  exact congrArg (fun s => Pr{let z ← law (k (P s)) p₃.2}[q z]) (reads w hw p₁ h₁ p₂ h₂ p₃ h₃)

end Program

/-! ## The hash calls of the games -/

section Hashes

variable {Th : HashInput → HashOutput}

/-- The hash calls of the byte oracle in the world with the streams. -/
abbrev liftedHash (aes : Aes) : Tsig.Hash C (OracleComp (unifSpec + StreamWorld HashSpec C)) :=
  mapHash (fun {_} oa => Dkg.liftStreams (C := C) oa) (romHash C aes).toHash

/-- A lane call of the lifted hash reads only the hash oracle. -/
theorem liftedHash_lanesQ (aes : Aes) (x : Array UInt64) :
    AllQueriesSatisfy ((liftedHash (C := C) aes).lanes x) (IsWorldHash HashSpec C) :=
  allQueries_liftStreams ((romHash_hashOnly (C := C) aes).1 x)

/-- A PRF call of the lifted hash reads only the hash oracle. -/
theorem liftedHash_prfQ (aes : Aes) (seed : Seed) (x : Tsig.Point) :
    AllQueriesSatisfy ((liftedHash (C := C) aes).prf seed x) (IsWorldHash HashSpec C) :=
  allQueries_liftStreams ((romHash_hashOnly (C := C) aes).2 seed x)

/-- At a base input, fixed answers that agree with the hash give its lane value. -/
theorem liftedHash_lanesTh (aes : Aes)
    (h : (t : (unifSpec + StreamWorld HashSpec C).Domain) → (unifSpec + StreamWorld HashSpec C).Range t)
    (hth : ∀ b, BaseMpcInput b → h (.inr (.inl b)) = Th b) (x : Array UInt64)
    (hx : BaseMpcInput (lanesBytes x)) :
    evalAt h ((liftedHash (C := C) aes).lanes x) = (fixedHash C Th).lanes x := by
  show evalAt h (Dkg.liftStreams (C := C) ((romHash C aes).lanes x)) = _
  rw [romHash_lanes_eq]
  simp only [Dkg.liftStreams, simulateQ_map, evalAt]
  simp [hth _ hx]
  rfl

/-- Hiding streams preserves the signing hash operations. -/
theorem hiddenHash_toHash_eq (aes : Aes) (D : Coalition C) :
    (hiddenHash (romHash C aes) D).toHash = liftedHash (C := C) aes := rfl

end Hashes

/-! ## The induction on `main` -/

section Main

variable {E : Type} {good : World HashSpec C → Prop}

/-- Two simulations of one computation have one law in each context, after a map of monads `Φ`,
when each query has one law in each context. -/
theorem LawEq.simulateQ_run (up : ∀ w w', good w → w ≤ w' → good w') {κ ι₀ : Type}
    {spec : OracleSpec κ} {spec₀ : OracleSpec ι₀} {S : Type}
    (Φ : ∀ {α}, OracleComp spec₀ α → OracleComp (unifSpec + StreamWorld HashSpec C) α)
    (hΦ : Cslib.IsMonadHom (OracleComp spec₀) (OracleComp (unifSpec + StreamWorld HashSpec C)) Φ)
    (implL implR : QueryImpl spec (StateT S (OracleComp spec₀)))
    (h : ∀ t s, LawEq good (Φ ((implL t).run s)) (Φ ((implR t).run s))) {α : Type}
    (oa : OracleComp spec α) (s : S) :
    LawEq good (Φ ((simulateQ implL oa).run s)) (Φ ((simulateQ implR oa).run s)) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure]
    exact LawEq.refl _ _
  | query_bind t k ih =>
    have split : ∀ impl : QueryImpl spec (StateT S (OracleComp spec₀)),
        (simulateQ impl (liftM (OracleSpec.query t) >>= k)).run s =
          (impl t).run s >>= fun p => (simulateQ impl (k p.1)).run p.2 :=
      fun _ => by simp
    rw [split, split, hΦ.map_bind, hΦ.map_bind]
    exact LawEq.bind up (h t s) fun p => ih p.1 p.2

/-- Two runs of `simulateQ` on two state types have one law in each context after the map `Φ`,
when each oracle has one law in each context after `Φ` on the states that `f` maps. -/
theorem LawEq.simulateQ_run_map (up : ∀ w w', good w → w ≤ w' → good w') {κ ι₀ : Type}
    {spec : OracleSpec κ} {spec₀ : OracleSpec ι₀}
    (Φ : ∀ {α}, OracleComp spec₀ α → OracleComp (unifSpec + StreamWorld HashSpec C) α)
    (hΦ : Cslib.IsMonadHom (OracleComp spec₀) (OracleComp (unifSpec + StreamWorld HashSpec C)) Φ)
    {S₁ S₂ : Type} (f : S₁ → S₂)
    (implL : QueryImpl spec (StateT S₁ (OracleComp spec₀)))
    (implR : QueryImpl spec (StateT S₂ (OracleComp spec₀)))
    (h : ∀ t s, LawEq good (Φ (Prod.map id f <$> (implL t).run s)) (Φ ((implR t).run (f s))))
    {α : Type} (oa : OracleComp spec α) (s : S₁) :
    LawEq good (Φ (Prod.map id f <$> (simulateQ implL oa).run s))
      (Φ ((simulateQ implR oa).run (f s))) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
    exact LawEq.refl _ _
  | query_bind t k ih =>
    have split : ∀ {S : Type} (impl : QueryImpl spec (StateT S (OracleComp spec₀))) (s : S),
        (simulateQ impl (liftM (OracleSpec.query t) >>= k)).run s =
          (impl t).run s >>= fun p => (simulateQ impl (k p.1)).run p.2 :=
      fun _ _ => by simp
    rw [split, split, map_bind, hΦ.map_bind, hΦ.map_bind]
    have step : LawEq good
        (Φ ((implL t).run s) >>= fun p => Φ (Prod.map id f <$> (simulateQ implL (k p.1)).run p.2))
        (Φ ((implL t).run s) >>= fun p => Φ ((simulateQ implR (k p.1)).run (f p.2))) :=
      LawEq.bind up (LawEq.refl _ _) fun p => ih p.1 p.2
    refine step.trans ?_
    have e : (Φ ((implL t).run s) >>= fun p => Φ ((simulateQ implR (k p.1)).run (f p.2))) =
        Φ (Prod.map id f <$> (implL t).run s) >>= fun p => Φ ((simulateQ implR (k p.1)).run p.2) := by
      rw [hΦ.map_map, bind_map_left]
      rfl
    rw [e]
    exact LawEq.bind up (h t s) fun _ => LawEq.refl _ _

end Main

/-! ## The byte oracle -/

section Byte

/-- Lifting into the stream world preserves pure results and sequencing. -/
theorem liftStreams_isMonadHom {ι : Type} {hs : OracleSpec ι} :
    Cslib.IsMonadHom (OracleComp (unifSpec + hs)) (OracleComp (unifSpec + StreamWorld hs C))
      (fun {α} (oa : OracleComp (unifSpec + hs) α) => Dkg.liftStreams (C := C) oa) :=
  simulateQ_isMonadHom _

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]

/-- A computation of the byte oracle in the world with the streams runs as in the lazy model and
keeps the cache of the streams. -/
theorem run_liftStreams {α : Type} (oa : OracleComp (unifSpec + hs) α) (c : hs.QueryCache)
    (s : (StreamInput C →ₒ Bit).QueryCache) :
    (simulateQ worldImpl (Dkg.liftStreams (C := C) oa)).run (c, s) =
      (fun p => (p.1, (p.2, s))) <$> (simulateQ hs.romImpl oa).run c := by
  have e : (hashImpl : QueryImpl (unifSpec + hs) (StateT hs.QueryCache ProbComp)) = hs.romImpl := by
    funext t
    rcases t with n | x <;> rfl
  rw [simulateQ_liftStreams, ← e]

/-- The acceptance on the byte oracle is the acceptance of the lifted game in the world with the
streams. -/
theorem accepts_eq_streamAccepts (cache : hs.QueryCache) (game : OracleComp (unifSpec + hs) Bool) :
    accepts cache game = streamAccepts (C := C) cache (Dkg.liftStreams (C := C) game) := by
  rw [streamAccepts_eq_world]
  simp only [accepts, runIn, lazyFrom, pure_bind, StateT.run'_eq, run_liftStreams, Functor.map_map]
  rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Lifting the clear evaluation gives the clear evaluation with the lifted hash. -/
theorem liftStreams_clear {P : Type} (h : Tsig.Hash C (OracleComp (unifSpec + hs)))
    (seeds : C.Term → Seed) (p : Program P) (pub : P) :
    Dkg.liftStreams (C := C) (Program.clear h seeds p pub) =
      Program.clear (mapHash (fun {_} oa => Dkg.liftStreams (C := C) oa) h) seeds p pub := by
  unfold Program.clear Dkg.liftStreams
  rw [simulateQ_clearFrom]

end Byte

end ThresholdLeanXmss.Mpc
