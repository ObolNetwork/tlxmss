module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.CheckCoinLaw

/-!
# The pad coupling of the first coin

The draws of the first coin in the emulated run, with a pad on the stream of one hidden term, have
the law of the draws with no pad.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ThresholdLeanXmss.Mpc (Transports)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E : Type} {P : Type} [fieldE : Field E] [bitAlgebra : Algebra Bit E] (K : Constants C E)
  (R : Run C P)

/-- The coupling of the local steps of all operators of one cut with themselves, from the coupling
of the local steps of each live honest operator. -/
private theorem roundLocals_transports_self
    {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
    {C : Committee} {E : Type} {P : Type} [Field E] [Algebra Bit E] (R : Run C P) {σ : Type} (c : Cut C P (World hs C) σ) (ρ₀ idx : ℕ)
    (pad : KeyName C → ℕ → Bit)
    (start : DrawInv R.D R.keyL R.keyR ρ₀ idx pad c.2 c.2 c.2 c.2) {ρ α : Type}
    (loc : ExecState C P → OracleComp (unifSpec + StreamWorld hs C) ρ)
    (out : ExecState C P → ρ → Mail C E)
    (post : ExecState C P → ρ → Mail C E → OracleComp (unifSpec + StreamWorld hs C) (Option α))
    (Q : C.Party → ρ → ρ → Prop)
    (hloc : ∀ i a, i ∉ R.D.1 → c.1.2 i = some a → ∀ wL wR,
      DrawInv R.D R.keyL R.keyR ρ₀ idx pad c.2 c.2 wL wR →
      Transports 0 (fun x y : ρ × World hs C =>
          Q i x.1 y.1 ∧ DrawInv R.D R.keyL R.keyR ρ₀ idx pad c.2 c.2 x.2 y.2)
        ((simulateQ worldImpl (loc a)).run wL) ((simulateQ worldImpl (loc a)).run wR)) :
    Transports 0
      (fun x y : (C.Party → Option ρ) × World hs C =>
        (∀ i, (x.1 i = none ↔ (i ∈ R.D.1 ∨ c.1.2 i = none)) ∧ (y.1 i = none ↔ x.1 i = none) ∧
          ∀ rL rR, x.1 i = some rL → y.1 i = some rR → Q i rL rR) ∧
        DrawInv R.D R.keyL R.keyR ρ₀ idx pad c.2 c.2 x.2 y.2)
      ((OverPermutation.sequenceFin (roundLocal worldRoles R.D
        (cutRound loc out post c.1.2).1)).run c.2)
      ((OverPermutation.sequenceFin (roundLocal worldRoles R.D
        (cutRound loc out post c.1.2).1)).run c.2) := by
  refine transports_sequenceFin (DrawInv R.D R.keyL R.keyR ρ₀ idx pad c.2 c.2) _ _
    (fun i (x y : Option ρ) =>
      (x = none ↔ (i ∈ R.D.1 ∨ c.1.2 i = none)) ∧ (y = none ↔ x = none) ∧
        ∀ rL rR, x = some rL → y = some rR → Q i rL rR)
    (fun i wL wR inv => ?_) c.2 c.2 start
  unfold roundLocal cutRound
  by_cases hi : i ∈ R.D.1
  · simp only [hi, ite_true, StateT.run_pure]
    exact transports_pure _ _ _ ⟨⟨by simp , Iff.rfl, fun _ _ h => by cases h⟩, inv⟩
  · simp only [hi, ite_false]
    cases ha : c.1.2 i with
    | none =>
      simp only [Option.map_none, StateT.run_pure]
      exact transports_pure _ _ _ ⟨⟨by simp, Iff.rfl, fun _ _ h => by cases h⟩, inv⟩
    | some a =>
      simp only [Option.map_some, worldRoles, StateT.run_map]
      refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_
        (transports_map_map (hloc i a hi ha wL wR inv) _ _)
      rintro x y ⟨x₀, y₀, ⟨h1, h2⟩, rfl, rfl⟩
      exact ⟨⟨by simp , by simp, fun rL rR hL hR => by
        obtain rfl : x₀.1 = rL := Option.some.inj hL
        obtain rfl : y₀.1 = rR := Option.some.inj hR
        exact h1⟩, h2⟩

/-- The run whose real seeds are the seeds of the emulated run. -/
def Run.emuRun : Run C P :=
  { R with dealing := { R.dealing with seed := R.emuSeeds, pair := R.emuPairs } }

omit [Field E] [Algebra Bit E] in
/-- The emulated run keeps the emulated term seeds. -/
theorem Run.emuRun_emuSeeds : R.emuRun.emuSeeds = R.emuSeeds := by
  funext T
  by_cases h : KnownTo R.D.1 T <;> simp [Run.emuRun, Run.emuSeeds, Dealing.emuSeeds, h]

omit [Field E] [Algebra Bit E] in
/-- The emulated run keeps the emulated pair keys. -/
theorem Run.emuRun_emuPairs : R.emuRun.emuPairs = R.emuPairs := by
  funext p
  by_cases h : Hidden R.D (.pair p) <;> simp [Run.emuRun, Run.emuPairs, h]

/-- The pad `u` on the bits of the first `coins N` elements of the stream of the term `T₀`. -/
private def firstPad (N : ℕ) (T₀ : C.Term) (u : Fin ((coins N + Nat.clog 2 (viewBitsOf N))) → Fin elementBits → Bit) :
    KeyName C → ℕ → Bit := fun n p =>
  if h : n = .term T₀ ∧ p / elementBits < (coins N + Nat.clog 2 (viewBitsOf N)) then
    u ⟨p / elementBits, h.2⟩ ⟨p % elementBits, Nat.mod_lt _ (by simp [elementBits])⟩
  else 0

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem elementPad_firstPad_ne (D : Coalition C) (N : ℕ) (T₀ : C.Term)
    (u : Fin ((coins N + Nat.clog 2 (viewBitsOf N))) → Fin elementBits → Bit) {n : KeyName C} (hn : n ≠ .term T₀)
    (count g : ℕ) : elementPad D (firstPad N T₀ u) n count g = 0 := by
  funext b
  simp [elementPad, firstPad, hn]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem elementPad_firstPad_self (D : Coalition C) (N : ℕ) (T₀ : C.Term)
    (u : Fin ((coins N + Nat.clog 2 (viewBitsOf N))) → Fin elementBits → Bit) (hidden : Hidden D (.term T₀))
    (g : Fin ((coins N + Nat.clog 2 (viewBitsOf N)))) : elementPad D (firstPad N T₀ u) (.term T₀) ((coins N + Nat.clog 2 (viewBitsOf N))) g = u g := by
  funext b
  have hb := b.2
  have hg := g.2
  have hdiv : (elementBits * g + b) / elementBits = g := by
    rw [Nat.mul_add_div (by simp [elementBits]), Nat.div_eq_of_lt hb, add_zero]
  have hmod : (elementBits * g + b) % elementBits = b := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  have hlt : elementBits * g + b < elementBits * (coins N + Nat.clog 2 (viewBitsOf N)) := by
    have : (g : ℕ) + 1 ≤ (coins N + Nat.clog 2 (viewBitsOf N)) := hg
    calc elementBits * g + b < elementBits * g + elementBits := by omega
      _ = elementBits * (g + 1) := by ring
      _ ≤ elementBits * (coins N + Nat.clog 2 (viewBitsOf N)) := Nat.mul_le_mul_left _ this
  unfold elementPad firstPad
  rw [ite_eq_left ⟨hlt, hidden⟩, dite_eq_left ⟨rfl, by rw [hdiv]; exact hg⟩]
  congr 1
  · exact Fin.ext hdiv
  · exact Fin.ext hmod

/-- The draws of the first coin in the emulated run, with the pad `firstPad` on a hidden term, are
coupled with the draws with no pad. -/
private theorem firstDraws_padTransports (real : Hash C (OracleComp (unifSpec + hs))) {pre : Program P}
    {s : Sym} {σ : Type} {cL cR : Cut C P (World hs C) σ} (rel : Related real R pre s cL cR)
    (window : R.window (R.label pre)) (N : ℕ) (T₀ : C.Term)
    (u : Fin ((coins N + Nat.clog 2 (viewBitsOf N))) → Fin elementBits → Bit) :
    Transports 0
      (fun x y : (C.Party → Option (PrssOutput C E)) × World hs C =>
        ∀ i, (x.1 i = none ↔ (i ∈ R.D.1 ∨ cR.1.2 i = none)) ∧ (y.1 i = none ↔ x.1 i = none) ∧
          ∀ ra rb, x.1 i = some ra → y.1 i = some rb → ∀ T g, K.encode (ra.1 T g) =
            K.encode (rb.1 T g) +
              if i ∈ C.holders T then elementPad R.D (firstPad N T₀ u) (.term T) ((coins N + Nat.clog 2 (viewBitsOf N))) g else 0)
      (firstDraws K R real N cR) (firstDraws K R real N cR) := by
  have fresh : ∀ x : StreamInput C, x.2.1 = R.label pre → cR.2.2 x = none := fun x hx => by
    by_contra no
    have := rel.freshR x (Option.isSome_iff_ne_none.2 no) (hx ▸ window)
    omega
  have start : DrawInv R.emuRun.D R.emuRun.keyL R.emuRun.keyR (R.label pre) 1 (firstPad N T₀ u)
      cR.2 cR.2 cR.2 cR.2 :=
    { hash := rfl
      leL := le_rfl
      leR := le_rfl
      newL := fun x hx => Or.inl hx
      newR := fun x hx => Or.inl hx
      cells := fun n pos _ => Or.inl ⟨fresh _ rfl, fresh _ rfl⟩ }
  refine ThresholdLeanXmss.Mpc.transports_mono le_rfl (fun x y h => h.1)
    (roundLocals_transports_self R.emuRun cR (R.label pre) 1 (firstPad N T₀ u) start
      (firstLoc K R real N) (firstOut K N) (fun a rz inbox => pure (firstPost K N a rz inbox))
      (fun i ra rb => ∀ T g, K.encode (ra.1 T g) = K.encode (rb.1 T g) +
        if i ∈ C.holders T then elementPad R.D (firstPad N T₀ u) (.term T) ((coins N + Nat.clog 2 (viewBitsOf N))) g else 0)
      fun i a _ ha wL wR inv => ?_)
  have sb := rel.scheduleR i a ha
  simp only [firstLoc, sb.1, sb.2.2.2.2.2.2.2.1]
  have h := elementDraws_transports real K R.emuRun (R.label pre) 1 (firstPad N T₀ u) cR.2 cR.2 i
    ((coins N + Nat.clog 2 (viewBitsOf N))) wL wR inv
  rw [Run.emuRun_emuSeeds, Run.emuRun_emuPairs] at h
  exact ThresholdLeanXmss.Mpc.transports_mono le_rfl (fun a b hab => ⟨hab.1.1, hab.2⟩) h

/-- In the draws of the first coin in the emulated run, two honest holders of a hidden term have
the same values of the term below the count of the coins. -/
def FirstHoldersAgree (real : Hash C (OracleComp (unifSpec + hs))) (P : Type) : Prop :=
  ∀ R : Run C P, R.Proper → ∀ (s : Sym) (pre : Program P),
    pre ++ [.check] <+: R.program → pre.symFrom Sym.start = some s →
    s.stage = .rerandomized → ∀ {σ : Type} (cL cR : Cut C P (World hs C) σ),
      Related real R pre s cL cR → AllLive R.D cR.1.2 →
        ∀ x ∈ support (firstDraws K R real s.tupleBits cR), ∀ T, Hidden R.D (.term T) →
          ∀ i j ri rj, i ∉ R.D.1 → j ∉ R.D.1 → x.1 i = some ri → x.1 j = some rj →
            i ∈ C.holders T → j ∈ C.holders T → ∀ g < (coins s.tupleBits + Nat.clog 2 (viewBitsOf s.tupleBits)), ri.1 T g = rj.1 T g

/-- `FirstPadCoupling` from the agreement of the honest holders of a hidden term. -/
theorem firstPadCoupling_of_agree (real : Hash C (OracleComp (unifSpec + hs)))
    (agree : FirstHoldersAgree K real P) : FirstPadCoupling K real P := by
  intro R proper s pre path hsym hst σ cL cR rel live
  obtain ⟨T, hDT, hT⟩ := Finset.exists_superset_card_eq R.D.2
    (by have := C.one_le_t; simp [Committee.n]; omega)
  let T₀ : C.Term := ⟨T, hT⟩
  have hidden : Hidden R.D (.term T₀) := by
    rintro ⟨j, hj, hjh⟩
    exact (by simpa [Committee.holders, T₀] using hjh : j ∉ T) (hDT hj)
  obtain ⟨h₀, hh₀⟩ : (C.holders T₀).Nonempty := by
    rw [← Finset.card_pos]
    have := C.one_le_t
    simp [Committee.holders, T₀, Finset.card_compl, hT, Committee.n]
    omega
  have hon : h₀ ∉ R.D.1 := fun hd => hidden ⟨h₀, hd, hh₀⟩
  refine ⟨T₀, h₀, fun u => ?_⟩
  have window := R.window_of_path proper hsym path
  have someOf : ∀ (x : (C.Party → Option (PrssOutput C E)) × World hs C) j, j ∉ R.D.1 →
      (x.1 j = none ↔ (j ∈ R.D.1 ∨ cR.1.2 j = none)) → ∃ r, x.1 j = some r := fun x j hj h =>
    Option.ne_none_iff_exists'.1 fun e => (h.1 e).elim hj (Option.isSome_iff_ne_none.1 (live j hj))
  refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_
    (transports_support (firstDraws_padTransports K R real rel window s.tupleBits T₀ u)
      (fun _ => True) (fun b => b ∈ support (firstDraws K R real s.tupleBits cR))
      (fun _ _ => trivial) fun _ hb => hb)
  rintro a b ⟨hab, -, hb⟩ j hj
  obtain ⟨na, nb, hrel⟩ := hab j
  obtain ⟨ra, hra⟩ := someOf a j hj na
  obtain ⟨rb, hrb⟩ := someOf b j hj (by rw [nb]; exact na)
  obtain ⟨rb₀, hrb₀⟩ := someOf b h₀ hon (by rw [(hab h₀).2.1]; exact (hab h₀).1)
  refine ⟨ra, rb, hra, hrb, fun g => ⟨fun T' hT' => ?_, fun hjT => ⟨?_, ?_⟩⟩⟩
  · have e := hrel ra rb hra hrb T' g
    rw [elementPad_firstPad_ne R.D s.tupleBits T₀ u (fun h => hT' (by cases h; rfl))] at e
    exact K.encode.injective (by simpa using e)
  · simp only [padValue, hrb₀]
    exact agree R proper s pre path hsym hst cL cR rel live b hb T₀ hidden j h₀ rb rb₀ hj hon hrb
      hrb₀ hjT hh₀ g g.2
  · have e := hrel ra rb hra hrb T₀ g
    simpa only [hjT, ↓reduceIte, elementPad_firstPad_self R.D s.tupleBits T₀ u hidden g] using e

end ThresholdLeanXmss.Mpc
