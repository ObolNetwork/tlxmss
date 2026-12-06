module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Open
public import ThresholdLeanXmssDkg.Proofs.CheckAlgebra

/-!
# The coupling of the PRSS draws

The stream bits of one round label in the two runs.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open ThresholdLeanXmss.Mpc (Transports)
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee}

/-- The stream input of bit `pos` of the bit stream of the round label `ρ` and the index `idx`
under the key `k` with the name `n`. -/
def cell (n : KeyName C) (k : Seed) (ρ pos : ℕ) (idx : ℕ := 0) : StreamInput C := ((n, k), ρ, idx, pos)

/-- **Draw invariant**. The hash caches agree and added stream cells have label `ρ`.
Corresponding hidden cells are fresh in both runs or differ by their pad. -/
structure DrawInv (D : Coalition C) (keyL keyR : KeyName C → Seed) (ρ idx : ℕ)
    (pad : KeyName C → ℕ → Bit) (cL cR wL wR : World hs C) : Prop where
  hash : wL.1 = wR.1
  leL : cL ≤ wL
  leR : cR ≤ wR
  newL : ∀ x, (wL.2 x).isSome → (cL.2 x).isSome ∨ x.2.1 = ρ
  newR : ∀ x, (wR.2 x).isSome → (cR.2 x).isSome ∨ x.2.1 = ρ
  cells : ∀ n pos, Hidden D n →
    (wL.2 (cell n (keyL n) ρ pos idx) = none ∧ wR.2 (cell n (keyR n) ρ pos idx) = none) ∨
    ∃ v : Bit, wR.2 (cell n (keyR n) ρ pos idx) = some v ∧
      wL.2 (cell n (keyL n) ρ pos idx) = some (v + pad n pos)

/-- One stream bit in the two runs. Under a known key the two runs use one key and get one bit.
Under a hidden key the bits differ by the pad. -/
private theorem streamBit_transports (real : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)
    (keyL keyR : KeyName C → Seed) (ρ : ℕ) {idx : ℕ} (pad : KeyName C → ℕ → Bit) (cL cR : World hs C)
    (n : KeyName C) (kL kR : Seed) (pos : ℕ)
    (hidden : Hidden D n → kL = keyL n ∧ kR = keyR n) (known : ¬ Hidden D n → kL = kR)
    (wL wR : World hs C) (inv : DrawInv D keyL keyR ρ idx pad cL cR wL wR) :
    Transports 0
      (fun a b : Bit × World hs C =>
        a.1 = b.1 + (if Hidden D n then pad n pos else 0) ∧
          DrawInv D keyL keyR ρ idx pad cL cR a.2 b.2)
      ((simulateQ worldImpl ((hiddenHash real D).stream n kL ρ idx pos)).run wL)
      ((simulateQ worldImpl ((hiddenHash real D).stream n kR ρ idx pos)).run wR) := by
  by_cases h : Hidden D n
  · obtain ⟨rfl, rfl⟩ := hidden h
    have eL : (simulateQ worldImpl ((hiddenHash real D).stream n (keyL n) ρ idx pos)).run wL =
        (fun r => (r.1, (wL.1, r.2))) <$>
          ((StreamInput C →ₒ Bit).randomOracle (cell n (keyL n) ρ pos idx)).run wL.2 := by
      simp [hiddenHash, h, worldImpl, cell]
    have eR : (simulateQ worldImpl ((hiddenHash real D).stream n (keyR n) ρ idx pos)).run wR =
        (fun r => (r.1, (wR.1, r.2))) <$>
          ((StreamInput C →ₒ Bit).randomOracle (cell n (keyR n) ρ pos idx)).run wR.2 := by
      simp [hiddenHash, h, worldImpl, cell]
    rw [eL, eR]
    simp only [h, ite_true]
    rcases inv.cells n pos h with ⟨hL, hR⟩ | ⟨v, hR, hL⟩
    · refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_
        (transports_map_map (transports_stream_fresh wL.2 wR.2 _ _ hL hR (pad n pos)) _ _)
      rintro a b ⟨a₀, b₀, ⟨e1, e2, e3⟩, rfl, rfl⟩
      refine ⟨e1, ?_⟩
      exact
        { hash := inv.hash
          leL := ⟨inv.leL.1, inv.leL.2.trans (by rw [e2]; exact QueryCache.le_cacheQuery _ hL)⟩
          leR := ⟨inv.leR.1, inv.leR.2.trans (by rw [e3]; exact QueryCache.le_cacheQuery _ hR)⟩
          newL := fun x hx => by
            have hx' : (a₀.2 x).isSome := hx
            rw [e2, QueryCache.isSome_cacheQuery_apply_iff] at hx'
            rcases hx' with rfl | hx'
            · exact Or.inr rfl
            · exact inv.newL x hx'
          newR := fun x hx => by
            have hx' : (b₀.2 x).isSome := hx
            rw [e3, QueryCache.isSome_cacheQuery_apply_iff] at hx'
            rcases hx' with rfl | hx'
            · exact Or.inr rfl
            · exact inv.newR x hx'
          cells := fun n' pos' h' => by
            show (a₀.2 _ = none ∧ b₀.2 _ = none) ∨ ∃ v : Bit, b₀.2 _ = some v ∧ a₀.2 _ = some _
            by_cases same : n' = n ∧ pos' = pos
            · obtain ⟨rfl, rfl⟩ := same
              refine Or.inr ⟨b₀.1, ?_, ?_⟩
              · rw [e3, QueryCache.cacheQuery_self]
              · rw [e2, QueryCache.cacheQuery_self, e1]
            · have neL : cell n' (keyL n') ρ pos' idx ≠ cell n (keyL n) ρ pos idx := by
                intro e
                simp only [cell, Prod.mk.injEq] at e
                exact same ⟨e.1.1, e.2.2.2⟩
              have neR : cell n' (keyR n') ρ pos' idx ≠ cell n (keyR n) ρ pos idx := by
                intro e
                simp only [cell, Prod.mk.injEq] at e
                exact same ⟨e.1.1, e.2.2.2⟩
              rw [e2, e3, QueryCache.cacheQuery_of_ne _ _ neL, QueryCache.cacheQuery_of_ne _ _ neR]
              exact inv.cells n' pos' h' }
    · rw [QueryImpl.withCaching_run_some _ hL, QueryImpl.withCaching_run_some _ hR]
      simp only [map_pure]
      exact transports_pure _ _ _ ⟨rfl, inv⟩
  · have e := known h
    subst e
    have eL : ∀ w : World hs C,
        (simulateQ worldImpl ((hiddenHash real D).stream n kL ρ idx pos)).run w =
          (simulateQ worldImpl (Dkg.liftStreams (C := C) (real.stream n kL ρ idx pos))).run w := by
      intro w
      simp [hiddenHash, h]
    rw [eL, eL]
    simp only [h, ite_false, add_zero]
    refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_
      (transports_liftStreams (real.stream n kL ρ idx pos) wL wR inv.hash)
    rintro a b ⟨e1, e2, e3, e4, e5⟩
    refine ⟨e1, ?_⟩
    exact
      { hash := e2
        leL := ⟨inv.leL.1.trans e5, by rw [e3]; exact inv.leL.2⟩
        leR := ⟨inv.leR.1.trans (by rw [← e2, ← inv.hash]; exact e5), by rw [e4]; exact inv.leR.2⟩
        newL := fun x hx => inv.newL x (by rw [← e3]; exact hx)
        newR := fun x hx => inv.newR x (by rw [← e4]; exact hx)
        cells := fun n' pos' h' => by rw [e3, e4]; exact inv.cells n' pos' h' }

/-! ## The coupling of a list of steps -/

/-- **Aligned results**. Each input has corresponding outputs in the two lists that satisfy `Q`.
-/
def Aligned {α β γ : Type} (Q : γ → α → β → Prop) (l : List γ) (a : List α) (b : List β) : Prop :=
  a.length = l.length ∧ b.length = l.length ∧
    ∀ (k : ℕ) (c : γ), l[k]? = some c → ∃ x y, a[k]? = some x ∧ b[k]? = some y ∧ Q c x y

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The coupling of the steps of a list, one after the other. When the step of each entry keeps the
relation `J` of the two worlds and gives results with `Q`, the steps of the list keep `J` and give
results with `Q` at each entry. -/
theorem transports_mapM {WL WR α β γ : Type} (J : WL → WR → Prop) (Q : γ → α → β → Prop) :
    ∀ (l : List γ) (X : γ → StateT WL ProbComp α) (Y : γ → StateT WR ProbComp β),
      (∀ c ∈ l, ∀ wL wR, J wL wR →
        Transports 0 (fun a b => Q c a.1 b.1 ∧ J a.2 b.2) ((X c).run wL) ((Y c).run wR)) →
      ∀ wL wR, J wL wR →
        Transports 0 (fun a b => Aligned Q l a.1 b.1 ∧ J a.2 b.2)
          ((l.mapM X).run wL) ((l.mapM Y).run wR)
  | [], X, Y, _, wL, wR, hJ => by
      simp only [List.mapM_nil, StateT.run_pure]
      exact transports_pure _ _ _ ⟨⟨rfl, rfl, fun k c h => by simp at h⟩, hJ⟩
  | c :: l, X, Y, h, wL, wR, hJ => by
      simp only [List.mapM_cons]
      have step := transports_bind_run (ε' := 0)
        (S := fun (a : List α × WL) (b : List β × WR) => Aligned Q (c :: l) a.1 b.1 ∧ J a.2 b.2)
        (f := fun x => l.mapM X >>= fun xs => pure (x :: xs))
        (g := fun y => l.mapM Y >>= fun ys => pure (y :: ys))
        (h c List.mem_cons_self wL wR hJ) fun a b hab => by
          have rest := transports_bind_run (ε := 0) (ε' := 0)
            (S := fun (a' : List α × WL) (b' : List β × WR) =>
              Aligned Q (c :: l) a'.1 b'.1 ∧ J a'.2 b'.2)
            (f := fun xs => pure (a.1 :: xs)) (g := fun ys => pure (b.1 :: ys))
            (transports_mapM J Q l X Y (fun c' hc' => h c' (List.mem_cons_of_mem c hc')) a.2 b.2
              hab.2)
            fun a' b' hab' => by
              simp only [StateT.run_pure]
              obtain ⟨⟨la, lb, hk⟩, hJ'⟩ := hab'
              refine transports_pure _ _ _ ⟨⟨by simp [la], by simp [lb], fun k c' hc' => ?_⟩, hJ'⟩
              cases k with
              | zero =>
                obtain rfl : c = c' := by simpa using hc'
                exact ⟨a.1, b.1, rfl, rfl, hab.1⟩
              | succ k =>
                obtain ⟨x, y, hx, hy, hq⟩ := hk k c' (by simpa using hc')
                exact ⟨x, y, by simpa using hx, by simpa using hy, hq⟩
          simpa using rest
      simpa using step

/-- The steps of a list in the proof world. -/
theorem simulateQ_mapM {α β : Type} (f : α → OracleComp (unifSpec + StreamWorld hs C) β) :
    ∀ l : List α, simulateQ worldImpl (l.mapM f) = l.mapM fun a => simulateQ worldImpl (f a)
  | [] => by simp
  | a :: l => by
    simp only [List.mapM_cons, simulateQ_bind, simulateQ_pure, simulateQ_mapM f l]

/-! ## The bits of one stream -/

/-- Known streams give equal bits in both runs. Hidden stream bits differ by their pads. -/
private theorem prgBits_transports (real : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)
    (keyL keyR : KeyName C → Seed) (ρ : ℕ) {idx : ℕ} (pad : KeyName C → ℕ → Bit) (cL cR : World hs C)
    (n : KeyName C) (kL kR : Seed) (count : ℕ)
    (hidden : Hidden D n → kL = keyL n ∧ kR = keyR n) (known : ¬ Hidden D n → kL = kR)
    (wL wR : World hs C) (inv : DrawInv D keyL keyR ρ idx pad cL cR wL wR) :
    Transports 0
      (fun a b : (ℕ → Bit) × World hs C =>
        (∀ g, a.1 g = b.1 g + (if g < count ∧ Hidden D n then pad n g else 0)) ∧
          DrawInv D keyL keyR ρ idx pad cL cR a.2 b.2)
      ((simulateQ worldImpl (prgBits (hiddenHash real D) n kL ρ idx count)).run wL)
      ((simulateQ worldImpl (prgBits (hiddenHash real D) n kR ρ idx count)).run wR) := by
  unfold prgBits
  simp only [simulateQ_bind, simulateQ_pure, simulateQ_mapM]
  have step := transports_bind_run (ε' := 0)
    (S := fun (a b : (ℕ → Bit) × World hs C) =>
      (∀ g, a.1 g = b.1 g + (if g < count ∧ Hidden D n then pad n g else 0)) ∧
        DrawInv D keyL keyR ρ idx pad cL cR a.2 b.2)
    (f := fun bits : List Bit => pure fun g => bits.getD g 0)
    (g := fun bits : List Bit => pure fun g => bits.getD g 0)
    (transports_mapM (DrawInv D keyL keyR ρ idx pad cL cR)
      (fun (pos : ℕ) (x y : Bit) => x = y + (if Hidden D n then pad n pos else 0))
      (List.range count) _ _
      (fun pos _ wL' wR' inv' =>
        streamBit_transports real D keyL keyR ρ pad cL cR n kL kR pos hidden known wL' wR' inv')
      wL wR inv)
    fun a b hab => by
      simp only [StateT.run_pure]
      obtain ⟨⟨la, lb, hk⟩, inv'⟩ := hab
      refine transports_pure _ _ _ ⟨fun g => ?_, inv'⟩
      show a.1.getD g 0 = b.1.getD g 0 + _
      by_cases hg : g < count
      · obtain ⟨x, y, hx, hy, hq⟩ := hk g g (by simp [hg])
        simp only [List.getD_eq_getElem?_getD, hx, hy, Option.getD_some, hg, true_and]
        exact hq
      · have na : a.1[g]? = none := by
          rw [List.getElem?_eq_none_iff, la, List.length_range]
          omega
        have nb : b.1[g]? = none := by
          rw [List.getElem?_eq_none_iff, lb, List.length_range]
          omega
        simp [List.getD_eq_getElem?_getD, na, nb, hg]
  rw [zero_add] at step
  exact step

/-! ## The PRSS draws of one operator -/

section Draws

variable {E P : Type}

/-- The key of each name in the real run. -/
def Run.keyL (R : Run C P) : KeyName C → Seed
  | .term T => R.dealing.seed T
  | .pair p => R.dealing.pair p
  | .parameter => zeroSeed

/-- The key of each name in the emulated run. -/
def Run.keyR (R : Run C P) : KeyName C → Seed
  | .term T => R.emuSeeds T
  | .pair p => R.emuPairs p
  | .parameter => zeroSeed

/-- The pad of bit `g` of the stream of term `T` at operator `i`. -/
def padTerm (D : Coalition C) (pad : KeyName C → ℕ → Bit) (i : C.Party) (count : ℕ) (T : C.Term)
    (g : ℕ) : Bit :=
  if i ∈ C.holders T ∧ g < count ∧ Hidden D (.term T) then pad (.term T) g else 0

/-- The pad of bit `g` of the stream of the pair of operator `i` with operator `j`. -/
def padPair (D : Coalition C) (pad : KeyName C → ℕ → Bit) (i : C.Party) (count : ℕ) (j : C.Party)
    (g : ℕ) : Bit :=
  if h : j = i then 0
  else if g < count ∧ Hidden D (.pair (C.pairOf i j (Ne.symm h))) then
    pad (.pair (C.pairOf i j (Ne.symm h))) g
  else 0

variable [fieldE : Field E] [bitAlgebra : Algebra Bit E]

/-- Each operator draws the streams of its held terms and pairs at label `ρ` and index `idx`. -/
def prssDraws {Rv : Type} [Zero Rv] (codec : Codec (StreamWorld hs C) C E Rv) (ctx : Context C)
    (ρ idx count : ℕ) : OracleComp (unifSpec + StreamWorld hs C) (PrssOutput C Rv) := do
  let r ← C.terms.mapM fun T =>
    if ctx.self ∈ C.holders T then codec.draw (.term T) (ctx.prss.term T) ρ idx count
    else pure fun _ => 0
  let Z ← C.parties.mapM fun j =>
    if h : j = ctx.self then pure fun _ => 0
    else codec.draw (.pair (C.pairOf ctx.self j (Ne.symm h))) (ctx.prss.pair j) ρ idx count
  pure (fun T => r.getD (C.terms.idxOf T) fun _ => 0, fun j => Z.getD j.val fun _ => 0)

/-- If the codec couples each named stream, the operator's term and pair draws satisfy the
corresponding relations. Both runs use zero for an unheld term or a self-pair. -/
private theorem prssDraws_transports
    {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
    {C : Committee} {E : Type} {P : Type} [Field E] [Algebra Bit E] {Rv : Type} [Zero Rv]
    (_real : Hash C (OracleComp (unifSpec + hs)))
    (R : Run C P) (ρ idx : ℕ) (pad : KeyName C → ℕ → Bit) (cL cR : World hs C) (i : C.Party)
    (count : ℕ) (codec : Codec (StreamWorld hs C) C E Rv)
    (Q : KeyName C → (ℕ → Rv) → (ℕ → Rv) → Prop)
    (draw : ∀ n kL kR, (Hidden R.D n → kL = R.keyL n ∧ kR = R.keyR n) → (¬ Hidden R.D n → kL = kR) →
      ∀ wL wR, DrawInv R.D R.keyL R.keyR ρ idx pad cL cR wL wR →
        Transports 0
          (fun a b : (ℕ → Rv) × World hs C =>
            Q n a.1 b.1 ∧ DrawInv R.D R.keyL R.keyR ρ idx pad cL cR a.2 b.2)
          ((simulateQ worldImpl (codec.draw n kL ρ idx count)).run wL)
          ((simulateQ worldImpl (codec.draw n kR ρ idx count)).run wR))
    (wL wR : World hs C) (inv : DrawInv R.D R.keyL R.keyR ρ idx pad cL cR wL wR) :
    Transports 0
      (fun a b : PrssOutput C Rv × World hs C =>
        ((∀ T, if i ∈ C.holders T then Q (.term T) (a.1.1 T) (b.1.1 T)
            else a.1.1 T = 0 ∧ b.1.1 T = 0) ∧
          ∀ j, if h : j = i then a.1.2 j = 0 ∧ b.1.2 j = 0
            else Q (.pair (C.pairOf i j (Ne.symm h))) (a.1.2 j) (b.1.2 j)) ∧
        DrawInv R.D R.keyL R.keyR ρ idx pad cL cR a.2 b.2)
      ((simulateQ worldImpl (prssDraws codec
        (contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i)) ρ idx count)).run wL)
      ((simulateQ worldImpl (prssDraws codec
        (contextOf i (keysOn R.param R.emuSeeds R.emuPairs i)) ρ idx count)).run wR) := by
  have terms : ∀ T ∈ C.terms, ∀ wL' wR', DrawInv R.D R.keyL R.keyR ρ idx pad cL cR wL' wR' →
      Transports 0
        (fun a b : (ℕ → Rv) × World hs C =>
          (if i ∈ C.holders T then Q (.term T) a.1 b.1 else a.1 = 0 ∧ b.1 = 0) ∧
            DrawInv R.D R.keyL R.keyR ρ idx pad cL cR a.2 b.2)
        ((simulateQ worldImpl (if (contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i)).self ∈
            C.holders T then codec.draw (.term T)
              ((contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i)).prss.term T) ρ idx count
          else pure fun _ => 0)).run wL')
        ((simulateQ worldImpl (if (contextOf i (keysOn R.param R.emuSeeds R.emuPairs i)).self ∈
            C.holders T then codec.draw (.term T)
              ((contextOf i (keysOn R.param R.emuSeeds R.emuPairs i)).prss.term T) ρ idx count
          else pure fun _ => 0)).run wR') := by
    intro T _ wL' wR' inv'
    by_cases hT : i ∈ C.holders T
    · have kL : (contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i)).prss.term T =
          R.dealing.seed T := by simp [contextOf, prssOf, keysOn, hT]
      have kR : (contextOf i (keysOn R.param R.emuSeeds R.emuPairs i)).prss.term T =
          R.emuSeeds T := by simp [contextOf, prssOf, keysOn, hT]
      simp only [contextOf, hT, ite_true] at kL kR ⊢
      rw [kL, kR]
      refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_
        (draw (.term T) (R.dealing.seed T) (R.emuSeeds T) (fun _ => ⟨rfl, rfl⟩) (fun h => ?_)
          wL' wR' inv')
      · rintro a b ⟨h1, h2⟩
        exact ⟨h1, h2⟩
      · have known : KnownTo R.D.1 T := by
          by_contra no
          exact h no
        simp [Run.emuSeeds, Dealing.emuSeeds, known]
    · simp only [contextOf, hT, ite_false, simulateQ_pure, StateT.run_pure]
      exact transports_pure _ _ _ ⟨⟨rfl, rfl⟩, inv'⟩
  have pairs : ∀ j ∈ C.parties, ∀ wL' wR', DrawInv R.D R.keyL R.keyR ρ idx pad cL cR wL' wR' →
      Transports 0
        (fun a b : (ℕ → Rv) × World hs C =>
          (if h : j = i then a.1 = 0 ∧ b.1 = 0
            else Q (.pair (C.pairOf i j (Ne.symm h))) a.1 b.1) ∧
            DrawInv R.D R.keyL R.keyR ρ idx pad cL cR a.2 b.2)
        ((simulateQ worldImpl (if h : j = (contextOf i (keysOn R.param R.dealing.seed R.dealing.pair
            i)).self then pure fun _ => 0
          else codec.draw
            (.pair (C.pairOf (contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i)).self j
              (Ne.symm h)))
            ((contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i)).prss.pair j) ρ idx count)).run
          wL')
        ((simulateQ worldImpl (if h : j = (contextOf i (keysOn R.param R.emuSeeds R.emuPairs
            i)).self then pure fun _ => 0
          else codec.draw
            (.pair (C.pairOf (contextOf i (keysOn R.param R.emuSeeds R.emuPairs i)).self j
              (Ne.symm h)))
            ((contextOf i (keysOn R.param R.emuSeeds R.emuPairs i)).prss.pair j) ρ idx count)).run
          wR') := by
    intro j _ wL' wR' inv'
    by_cases hj : j = i
    · show Transports 0 _
        ((simulateQ worldImpl (if h : j = i then pure fun _ => 0
          else codec.draw (.pair (C.pairOf i j (Ne.symm h)))
            ((contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i)).prss.pair j) ρ idx count)).run
          wL')
        ((simulateQ worldImpl (if h : j = i then pure fun _ => 0
          else codec.draw (.pair (C.pairOf i j (Ne.symm h)))
            ((contextOf i (keysOn R.param R.emuSeeds R.emuPairs i)).prss.pair j) ρ idx count)).run
          wR')
      rw [dite_eq_left hj, dite_eq_left hj]
      simp only [simulateQ_pure, StateT.run_pure]
      exact transports_pure _ _ _ ⟨by rw [dite_eq_left hj]; exact ⟨rfl, rfl⟩, inv'⟩
    · have kL : (contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i)).prss.pair j =
          R.dealing.pair (C.pairOf i j (Ne.symm hj)) := by simp [contextOf, prssOf, keysOn, hj]
      have kR : (contextOf i (keysOn R.param R.emuSeeds R.emuPairs i)).prss.pair j =
          R.emuPairs (C.pairOf i j (Ne.symm hj)) := by simp [contextOf, prssOf, keysOn, hj]
      show Transports 0 _
        ((simulateQ worldImpl (if h : j = i then pure fun _ => 0
          else codec.draw (.pair (C.pairOf i j (Ne.symm h)))
            ((contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i)).prss.pair j) ρ idx count)).run
          wL')
        ((simulateQ worldImpl (if h : j = i then pure fun _ => 0
          else codec.draw (.pair (C.pairOf i j (Ne.symm h)))
            ((contextOf i (keysOn R.param R.emuSeeds R.emuPairs i)).prss.pair j) ρ idx count)).run
          wR')
      rw [dite_eq_right hj, dite_eq_right hj, kL, kR]
      refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_
        (draw (.pair (C.pairOf i j (Ne.symm hj))) (R.dealing.pair (C.pairOf i j (Ne.symm hj)))
          (R.emuPairs (C.pairOf i j (Ne.symm hj))) (fun _ => ⟨rfl, rfl⟩)
          (fun h => by unfold Run.emuPairs; exact (ite_eq_right h).symm) wL' wR' inv')
      rintro a b ⟨h1, h2⟩
      exact ⟨by rw [dite_eq_right hj]; exact h1, h2⟩
  unfold prssDraws
  simp only [simulateQ_bind, simulateQ_pure, simulateQ_mapM]
  have step := transports_bind_run (ε' := 0)
    (S := fun (a b : PrssOutput C Rv × World hs C) =>
      ((∀ T, if i ∈ C.holders T then Q (.term T) (a.1.1 T) (b.1.1 T)
          else a.1.1 T = 0 ∧ b.1.1 T = 0) ∧
        ∀ j, if h : j = i then a.1.2 j = 0 ∧ b.1.2 j = 0
          else Q (.pair (C.pairOf i j (Ne.symm h))) (a.1.2 j) (b.1.2 j)) ∧
      DrawInv R.D R.keyL R.keyR ρ idx pad cL cR a.2 b.2)
    (transports_mapM (DrawInv R.D R.keyL R.keyR ρ idx pad cL cR)
      (fun (T : C.Term) (x y : ℕ → Rv) =>
        if i ∈ C.holders T then Q (.term T) x y else x = 0 ∧ y = 0)
      C.terms _ _ terms wL wR inv)
    (f := fun r => C.parties.mapM (fun j => simulateQ worldImpl
        (if h : j = (contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i)).self then
          pure fun _ => 0
        else codec.draw
          (.pair (C.pairOf (contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i)).self j
            (Ne.symm h)))
          ((contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i)).prss.pair j) ρ idx count)) >>=
      fun Z => pure (fun T => r.getD (C.terms.idxOf T) fun _ => 0,
        fun j => Z.getD j.val fun _ => 0))
    (g := fun r => C.parties.mapM (fun j => simulateQ worldImpl
        (if h : j = (contextOf i (keysOn R.param R.emuSeeds R.emuPairs i)).self then
          pure fun _ => 0
        else codec.draw
          (.pair (C.pairOf (contextOf i (keysOn R.param R.emuSeeds R.emuPairs i)).self j
            (Ne.symm h)))
          ((contextOf i (keysOn R.param R.emuSeeds R.emuPairs i)).prss.pair j) ρ idx count)) >>=
      fun Z => pure (fun T => r.getD (C.terms.idxOf T) fun _ => 0,
        fun j => Z.getD j.val fun _ => 0))
    fun a b hab => by
      obtain ⟨⟨_, _, hk⟩, inv'⟩ := hab
      have rest := transports_bind_run (ε := 0) (ε' := 0)
        (S := fun (a' b' : PrssOutput C Rv × World hs C) =>
          ((∀ T, if i ∈ C.holders T then Q (.term T) (a'.1.1 T) (b'.1.1 T)
              else a'.1.1 T = 0 ∧ b'.1.1 T = 0) ∧
            ∀ j, if h : j = i then a'.1.2 j = 0 ∧ b'.1.2 j = 0
              else Q (.pair (C.pairOf i j (Ne.symm h))) (a'.1.2 j) (b'.1.2 j)) ∧
          DrawInv R.D R.keyL R.keyR ρ idx pad cL cR a'.2 b'.2)
        (transports_mapM (DrawInv R.D R.keyL R.keyR ρ idx pad cL cR)
          (fun (j : C.Party) (x y : ℕ → Rv) =>
            if h : j = i then x = 0 ∧ y = 0 else Q (.pair (C.pairOf i j (Ne.symm h))) x y)
          C.parties _ _ pairs a.2 b.2 inv')
        (f := fun Z => pure (fun T => a.1.getD (C.terms.idxOf T) fun _ => 0,
          fun j => Z.getD j.val fun _ => 0))
        (g := fun Z => pure (fun T => b.1.getD (C.terms.idxOf T) fun _ => 0,
          fun j => Z.getD j.val fun _ => 0))
        fun a' b' hab' => by
          obtain ⟨⟨_, _, hk'⟩, inv''⟩ := hab'
          simp only [StateT.run_pure]
          refine transports_pure _ _ _ ⟨⟨fun T => ?_, fun j => ?_⟩, inv''⟩
          · obtain ⟨x, y, hx, hy, hq⟩ := hk (C.terms.idxOf T) T
              (List.getElem?_idxOf (ThresholdLeanXmss.Dkg.mem_terms T))
            show if i ∈ C.holders T then Q (.term T) (a.1.getD (C.terms.idxOf T) fun _ => 0)
                (b.1.getD (C.terms.idxOf T) fun _ => 0)
              else (a.1.getD (C.terms.idxOf T) fun _ => 0) = 0 ∧
                (b.1.getD (C.terms.idxOf T) fun _ => 0) = 0
            simp only [List.getD_eq_getElem?_getD, hx, hy, Option.getD_some]
            exact hq
          · obtain ⟨x, y, hx, hy, hq⟩ := hk' j.val j (by simp [Committee.parties])
            show if h : j = i then (a'.1.getD j.val fun _ => 0) = 0 ∧ (b'.1.getD j.val fun _ => 0) = 0
              else Q (.pair (C.pairOf i j (Ne.symm h))) (a'.1.getD j.val fun _ => 0)
                (b'.1.getD j.val fun _ => 0)
            simp only [List.getD_eq_getElem?_getD, hx, hy, Option.getD_some]
            exact hq
      rw [zero_add] at rest
      exact rest
  rw [zero_add] at step
  exact step

/-- The PRSS draws of bits of one operator in the two runs, with the pads at the hidden keys. -/
theorem rerandDraws_transports (real : Hash C (OracleComp (unifSpec + hs))) (R : Run C P) (ρ : ℕ)
    (pad : KeyName C → ℕ → Bit) (cL cR : World hs C) (i : C.Party) (count : ℕ)
    (wL wR : World hs C) (inv : DrawInv R.D R.keyL R.keyR ρ 0 pad cL cR wL wR) :
    Transports 0
      (fun a b : PrssOutput C Bit × World hs C =>
        ((∀ T g, a.1.1 T g = b.1.1 T g + padTerm R.D pad i count T g) ∧
          ∀ j g, a.1.2 j g = b.1.2 j g + padPair R.D pad i count j g) ∧
        DrawInv R.D R.keyL R.keyR ρ 0 pad cL cR a.2 b.2)
      ((simulateQ worldImpl (rerandDraws (E := E) (hiddenHash real R.D)
        (contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i)) ρ count)).run wL)
      ((simulateQ worldImpl (rerandDraws (E := E) (hiddenHash real R.D)
        (contextOf i (keysOn R.param R.emuSeeds R.emuPairs i)) ρ count)).run wR) := by
  refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_
    (prssDraws_transports real R ρ 0 pad cL cR i count (bitCodec (E := E) (hiddenHash real R.D))
      (fun n x y => ∀ g, x g = y g + if g < count ∧ Hidden R.D n then pad n g else 0)
      (fun n kL kR hidden known wL' wR' inv' =>
        prgBits_transports real R.D R.keyL R.keyR ρ pad cL cR n kL kR count hidden known wL' wR'
          inv')
      wL wR inv)
  rintro a b ⟨⟨hT, hP⟩, h2⟩
  refine ⟨⟨fun T g => ?_, fun j g => ?_⟩, h2⟩
  · have hT := hT T
    by_cases hi : i ∈ C.holders T
    · rw [ite_eq_left hi] at hT
      rw [hT g]
      simp [padTerm, hi]
    · rw [ite_eq_right hi] at hT
      rw [hT.1, hT.2]
      simp [padTerm, hi]
  · have hP := hP j
    by_cases hj : j = i
    · rw [dite_eq_left hj] at hP
      rw [hP.1, hP.2]
      simp [padPair, hj]
    · rw [dite_eq_right hj] at hP
      rw [hP g]
      simp [padPair, hj]

/-- The bit pads of a hidden stream determine the pad of each decoded element. -/
def elementPad (D : Coalition C) (pad : KeyName C → ℕ → Bit) (n : KeyName C) (count g : ℕ) :
    Fin elementBits → Bit := fun b =>
  if elementBits * g + b < elementBits * count ∧ Hidden D n then pad n (elementBits * g + b) else 0

/-- Known streams give equal elements in both runs. Hidden stream elements differ by their bit
pads. -/
private theorem elementDraw_transports (real : Hash C (OracleComp (unifSpec + hs))) (K : Constants C E)
    (D : Coalition C) (keyL keyR : KeyName C → Seed) (ρ : ℕ) {idx : ℕ}
    (pad : KeyName C → ℕ → Bit) (cL cR : World hs C) (n : KeyName C) (kL kR : Seed) (count : ℕ)
    (hidden : Hidden D n → kL = keyL n ∧ kR = keyR n) (known : ¬ Hidden D n → kL = kR)
    (wL wR : World hs C) (inv : DrawInv D keyL keyR ρ idx pad cL cR wL wR) :
    Transports 0
      (fun a b : (ℕ → E) × World hs C =>
        (∀ g, K.encode (a.1 g) = K.encode (b.1 g) + elementPad D pad n count g) ∧
          DrawInv D keyL keyR ρ idx pad cL cR a.2 b.2)
      ((simulateQ worldImpl ((elementCodec (hiddenHash real D) K).draw n kL ρ idx count)).run wL)
      ((simulateQ worldImpl ((elementCodec (hiddenHash real D) K).draw n kR ρ idx count)).run
        wR) := by
  have form : ∀ (k : Seed) (w : World hs C),
      (simulateQ worldImpl ((elementCodec (hiddenHash real D) K).draw n k ρ idx count)).run w =
        (fun p : (ℕ → Bit) × World hs C =>
            ((fun g => K.encode.symm fun b => p.1 (elementBits * g + b) : ℕ → E), p.2)) <$>
          (simulateQ worldImpl (prgBits (hiddenHash real D) n k ρ idx (elementBits * count))).run
            w := by
    intro k w
    simp only [elementCodec, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
      map_eq_bind_pure_comp, Function.comp_def]
  rw [form, form]
  refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_
    (transports_map_map (prgBits_transports real D keyL keyR ρ pad cL cR n kL kR
      (elementBits * count) hidden known wL wR inv) _ _)
  rintro a b ⟨a₀, b₀, ⟨h1, h2⟩, rfl, rfl⟩
  refine ⟨fun g => ?_, h2⟩
  funext b
  simp only [Equiv.apply_symm_apply, Pi.add_apply, elementPad]
  exact h1 _

/-- The PRSS draws of elements of one operator in the two runs, at the index `idx`, with the
pads of the bits at the hidden keys. -/
theorem elementDraws_transports (real : Hash C (OracleComp (unifSpec + hs))) (K : Constants C E)
    (R : Run C P) (ρ idx : ℕ) (pad : KeyName C → ℕ → Bit) (cL cR : World hs C) (i : C.Party)
    (count : ℕ) (wL wR : World hs C) (inv : DrawInv R.D R.keyL R.keyR ρ idx pad cL cR wL wR) :
    Transports 0
      (fun a b : PrssOutput C E × World hs C =>
        ((∀ T g, K.encode (a.1.1 T g) = K.encode (b.1.1 T g) +
            if i ∈ C.holders T then elementPad R.D pad (.term T) count g else 0) ∧
          ∀ j g, K.encode (a.1.2 j g) = K.encode (b.1.2 j g) +
            if h : j = i then 0 else elementPad R.D pad (.pair (C.pairOf i j (Ne.symm h))) count g) ∧
        DrawInv R.D R.keyL R.keyR ρ idx pad cL cR a.2 b.2)
      ((simulateQ worldImpl (prssDraws (elementCodec (hiddenHash real R.D) K)
        (contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i)) ρ idx count)).run wL)
      ((simulateQ worldImpl (prssDraws (elementCodec (hiddenHash real R.D) K)
        (contextOf i (keysOn R.param R.emuSeeds R.emuPairs i)) ρ idx count)).run wR) := by
  refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_
    (prssDraws_transports real R ρ idx pad cL cR i count (elementCodec (hiddenHash real R.D) K)
      (fun n x y => ∀ g, K.encode (x g) = K.encode (y g) + elementPad R.D pad n count g)
      (fun n kL kR hidden known wL' wR' inv' =>
        elementDraw_transports real K R.D R.keyL R.keyR ρ pad cL cR n kL kR count hidden known
          wL' wR' inv')
      wL wR inv)
  rintro a b ⟨⟨hT, hP⟩, h2⟩
  refine ⟨⟨fun T g => ?_, fun j g => ?_⟩, h2⟩
  · have hT := hT T
    by_cases hi : i ∈ C.holders T
    · rw [ite_eq_left hi] at hT
      rw [ite_eq_left hi]
      exact hT g
    · rw [ite_eq_right hi] at hT
      rw [ite_eq_right hi, hT.1, hT.2, add_zero]
  · have hP := hP j
    by_cases hj : j = i
    · rw [dite_eq_left hj] at hP
      rw [dite_eq_left hj, hP.1, hP.2, add_zero]
    · rw [dite_eq_right hj] at hP
      rw [dite_eq_right hj]
      exact hP g

/-! ## The PRSS draws of all operators -/

/-- The draws of operator `i` in the two runs differ by the pads. -/
def DrawRel (D : Coalition C) (pad : KeyName C → ℕ → Bit) (count : ℕ) (i : C.Party)
    (rzL rzR : PrssOutput C Bit) : Prop :=
  (∀ T g, rzL.1 T g = rzR.1 T g + padTerm D pad i count T g) ∧
    ∀ j g, rzL.2 j g = rzR.2 j g + padPair D pad i count j g

/-- **Relation after the draws**. The same honest operators have draws in both runs. Their draws
differ by the specified pads, and the worlds satisfy the draw invariant. -/
def DrawsMid (R : Run C P) (pad : KeyName C → ℕ → Bit) (ρ count : ℕ) {σ : Type}
    (cL cR : Cut C P (World hs C) σ)
    (a b : (C.Party → Option (PrssOutput C Bit)) × World hs C) : Prop :=
  (∀ i, (a.1 i = none ↔ (i ∈ R.D.1 ∨ cL.1.2 i = none)) ∧ (b.1 i = none ↔ a.1 i = none) ∧
      ∀ rzL rzR, a.1 i = some rzL → b.1 i = some rzR → DrawRel R.D pad count i rzL rzR) ∧
    DrawInv R.D R.keyL R.keyR ρ 0 pad cL.2 cR.2 a.2 b.2

/-- The coupling of the local steps of all operators before a round, from the coupling of the
local steps of each live honest operator at the index `idx` with the pads `pad`. The cuts are
related, and the round label of the cuts is a label of the session. -/
theorem roundLocals_transports
    {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
    {C : Committee} {E : Type} {P : Type} [Field E] [Algebra Bit E] (real : Hash C (OracleComp (unifSpec + hs))) (R : Run C P)
    {σ : Type} {pre : Program P} {s : Sym} {cL cR : Cut C P (World hs C) σ}
    (rel : Related real R pre s cL cR) (window : R.window (R.label pre)) {ρ α : Type} (idx : ℕ)
    (pad : KeyName C → ℕ → Bit) (loc : ExecState C P → OracleComp (unifSpec + StreamWorld hs C) ρ)
    (out : ExecState C P → ρ → Mail C E)
    (post : ExecState C P → ρ → Mail C E → OracleComp (unifSpec + StreamWorld hs C) (Option α))
    (Q : C.Party → ρ → ρ → Prop)
    (hloc : ∀ i a b, i ∉ R.D.1 → cL.1.2 i = some a → cR.1.2 i = some b → ∀ wL wR,
      DrawInv R.D R.keyL R.keyR (R.label pre) idx pad cL.2 cR.2 wL wR →
      Transports 0 (fun x y : ρ × World hs C =>
          Q i x.1 y.1 ∧ DrawInv R.D R.keyL R.keyR (R.label pre) idx pad cL.2 cR.2 x.2 y.2)
        ((simulateQ worldImpl (loc a)).run wL) ((simulateQ worldImpl (loc b)).run wR)) :
    Transports 0
      (fun x y : (C.Party → Option ρ) × World hs C =>
        (∀ i, (x.1 i = none ↔ (i ∈ R.D.1 ∨ cL.1.2 i = none)) ∧ (y.1 i = none ↔ x.1 i = none) ∧
          ∀ rL rR, x.1 i = some rL → y.1 i = some rR → Q i rL rR) ∧
        DrawInv R.D R.keyL R.keyR (R.label pre) idx pad cL.2 cR.2 x.2 y.2)
      ((OverPermutation.sequenceFin (roundLocal worldRoles R.D
        (cutRound loc out post cL.1.2).1)).run cL.2)
      ((OverPermutation.sequenceFin (roundLocal worldRoles R.D
        (cutRound loc out post cR.1.2).1)).run cR.2) := by
  have start : DrawInv R.D R.keyL R.keyR (R.label pre) idx pad cL.2 cR.2 cL.2 cR.2 :=
    { hash := rel.hash
      leL := le_rfl
      leR := le_rfl
      newL := fun x hx => Or.inl hx
      newR := fun x hx => Or.inl hx
      cells := fun n pos _ => by
        refine Or.inl ⟨?_, ?_⟩
        · by_contra no
          exact lt_irrefl _ (rel.freshL _ (Option.isSome_iff_ne_none.2 no) window)
        · by_contra no
          exact lt_irrefl _ (rel.freshR _ (Option.isSome_iff_ne_none.2 no) window) }
  refine transports_sequenceFin (DrawInv R.D R.keyL R.keyR (R.label pre) idx pad cL.2 cR.2) _ _
    (fun i (x y : Option ρ) =>
      (x = none ↔ (i ∈ R.D.1 ∨ cL.1.2 i = none)) ∧ (y = none ↔ x = none) ∧
        ∀ rL rR, x = some rL → y = some rR → Q i rL rR)
    (fun i wL wR inv => ?_) cL.2 cR.2 start
  unfold roundLocal cutRound
  by_cases hi : i ∈ R.D.1
  · simp only [hi, ite_true, StateT.run_pure]
    exact transports_pure _ _ _ ⟨⟨by simp , Iff.rfl, fun _ _ h => by cases h⟩, inv⟩
  · simp only [hi, ite_false]
    have hlive := rel.live i
    cases ha : cL.1.2 i with
    | none =>
      rw [ha] at hlive
      cases hb : cR.1.2 i with
      | none =>
        simp only [Option.map_none, StateT.run_pure]
        exact transports_pure _ _ _ ⟨⟨by simp, Iff.rfl, fun _ _ h => by cases h⟩, inv⟩
      | some b => rw [hb] at hlive; cases hlive
    | some a =>
      rw [ha] at hlive
      cases hb : cR.1.2 i with
      | none => rw [hb] at hlive; cases hlive
      | some b =>
        simp only [Option.map_some, worldRoles, StateT.run_map]
        refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_
          (transports_map_map (hloc i a b hi ha hb wL wR inv) _ _)
        rintro x y ⟨x₀, y₀, ⟨h1, h2⟩, rfl, rfl⟩
        exact ⟨⟨by simp , by simp, fun rL rR hL hR => by
          obtain rfl : x₀.1 = rL := Option.some.inj hL
          obtain rfl : y₀.1 = rR := Option.some.inj hR
          exact h1⟩, h2⟩

/-- The coupling of the PRSS draws of all operators, for each choice of the pads. The cuts are
related, and the round label of the cuts is a label of the session. -/
theorem rerandLocals_transports (real : Hash C (OracleComp (unifSpec + hs))) (K : Constants C E)
    (R : Run C P) {σ : Type} {pre : Program P} {s : Sym} {cL cR : Cut C P (World hs C) σ}
    (rel : Related real R pre s cL cR) (window : R.window (R.label pre))
    (pad : KeyName C → ℕ → Bit) :
    Transports 0 (DrawsMid R pad (R.label pre) s.pendingWidth cL cR)
      ((rerandLocals (E := E) real K R.D cL.1.2).run cL.2)
      ((rerandLocals (E := E) real K R.D cR.1.2).run cR.2) :=
  roundLocals_transports real R rel window 0 pad _ _ _ (fun i => DrawRel R.D pad s.pendingWidth i)
    fun i a b _ ha hb wL wR inv => by
      have sa := rel.scheduleL i a ha
      have sb := rel.scheduleR i b hb
      simp only [sa.1, sb.1, sa.2.2.2.2.2.2.2.1, sb.2.2.2.2.2.2.2.1, sa.2.2.2.2.2.1,
        sb.2.2.2.2.2.1]
      exact rerandDraws_transports (E := E) real R (R.label pre) pad cL.2 cR.2 i s.pendingWidth wL
        wR inv

end Draws

end ThresholdLeanXmss.Mpc
