module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.StepReshareRound

/-!
# The reshare of a slice step from the coupling of its draws

The reshare of slice step `j` transports `SliceInv j` to `SliceMid j` when the draws of the two runs
keep `ReshareMid` (`SliceReshareDraws`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open ThresholdLeanXmss.Mpc (Transports)
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal Finset

attribute [local instance] Classical.propDecidable

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E : Type} {P : Type} [Field E] [Algebra Bit E] (K : Constants C E)

/-- The values of the reshare of slice step `j` at an entry. -/
abbrev sliceVal (N j : ℕ) (e : SliceEntry C P E) : ℕ → E :=
  productValues K e.1.ctx (sliceProducts N e.2.1 j e.2.2.1)

/-- The last local step of the reshare of slice step `j`, with the new sharing and the run state. -/
def sliceReshareRest (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C))) (N j : ℕ)
    (e : SliceEntry C P E) (rz : PrssOutput C E) (inbox : Mail C E) :
    Option (SliceEntry C P E × Shares C E) :=
  some ((e.1, e.2.1, e.2.2.1, reshareRun hash K e.1.ctx 2
      (reshareZ hash K e.1.ctx (sliceVal K N j e) 2 rz inbox) e.2.2.2),
    reshareZ hash K e.1.ctx (sliceVal K N j e) 2 rz inbox)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The reshare of slice step `j` is a reshare round. -/
private theorem sliceReshareAt_oneRound (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C)))
    (N j : ℕ) (e : SliceEntry C P E) :
    sliceReshareAt hash K N j e =
      oneRound (checkDraws hash K e.1.ctx 0 2 e.2.2.2.label)
        (reshareOut hash K e.1.ctx (sliceVal K N j e) 2)
        (fun rz inbox => pure (sliceReshareRest K hash N j e rz inbox)) := by
  unfold sliceReshareAt
  rw [extendMult_run, map_oneRound]
  congr 1

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The soundness of a slice step reads the entries only through the state, the first coin, and
the vectors and the claim. -/
private theorem sliceSound_congr (R : Run C P) (N j : ℕ) {σ : Type} (c₀ : Cut C P (World hs C) σ)
    (x : (σ × (C.Party → Option (SliceEntry C P E))) × World hs C)
    (x' : (σ × (C.Party → Option (SliceEntry C P E))) × World hs C)
    (hF : (∀ i, i ∉ R.D.1 → (x.1.2 i).isSome) → ∀ {β : Type}
      (F : ExecState C P × List E × (Shares C E × Shares C E × E) → β) (i : C.Party),
      (x.1.2 i).map (fun e => F (e.1, e.2.1, e.2.2.1)) =
        (x'.1.2 i).map (fun e => F (e.1, e.2.1, e.2.2.1)))
    (h : SliceSound K R N j c₀ x') : SliceSound K R N j c₀ x := by
  intro all alive nosplit dev τ hτ
  have hF' := @hF all
  have all' : ∀ i, i ∉ R.D.1 → (x'.1.2 i).isSome := fun i hi => by
    have := hF' (fun _ => ()) i
    have hs := all i hi
    cases h1 : x.1.2 i with
    | none => rw [h1] at hs; cases hs
    | some e =>
      rw [h1] at this
      cases h2 : x'.1.2 i with
      | none => rw [h2] at this; cases this
      | some e' => rfl
  have hτ' : ∀ i e, x'.1.2 i = some e → e.2.1 = τ := fun i e he => by
    have := hF' (fun p => p.2.1) i
    rw [he] at this
    cases h1 : x.1.2 i with
    | none => rw [h1] at this; cases this
    | some e0 =>
      rw [h1] at this
      simp only [Option.map_some, Option.some.injEq] at this
      rw [← this]
      exact hτ i e0 h1
  have h1 : ∀ i, (x.1.2 i).map (fun e => e.2.2.1.2.2) = (x'.1.2 i).map (fun e => e.2.2.1.2.2) :=
    fun i => hF' (fun p => p.2.2.2.2) i
  have h2 : ∀ k i, (x.1.2 i).map (fun e => conv K e.1.ctx e.2.2.1.1 k) =
      (x'.1.2 i).map (fun e => conv K e.1.ctx e.2.2.1.1 k) :=
    fun k i => hF' (fun p => conv K p.1.ctx p.2.2.1 k) i
  have h3 : ∀ k i, (x.1.2 i).map (fun e => conv K e.1.ctx e.2.2.1.2.1 k) =
      (x'.1.2 i).map (fun e => conv K e.1.ctx e.2.2.1.2.1 k) :=
    fun k i => hF' (fun p => conv K p.1.ctx p.2.2.2.1 k) i
  simp only [h1, h2, h3]
  exact h all' alive nosplit dev τ hτ'

variable (real : Hash C (OracleComp (unifSpec + hs))) [Fintype E]

section ErrEq

variable (R : Run C P)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] in
/-- The new entry of the reshare of slice step `j` keeps the context and holds the new sharing. -/
private theorem sliceReshareRest_out (N j : ℕ) (e : SliceEntry C P E) (rz : PrssOutput C E)
    (inbox : Mail C E) (z : SliceEntry C P E × Shares C E)
    (h : sliceReshareRest K (hiddenHash real R.D) N j e rz inbox = some z) :
    z.1.1.ctx = e.1.ctx ∧
      z.2 = reshareZ (hiddenHash real R.D) K e.1.ctx (sliceVal K N j e) 2 rz inbox := by
  obtain rfl := (Option.some.inj h).symm
  exact ⟨rfl, rfl⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] in
/-- **The reshare error of a slice step.** The outputs of the reshare of slice step `j` keep
`ReshareErrEq` with `sliceProd` of the values of the honest `Conv` shares of the vectors before the
round, when the vectors have one value at the honest holders of each term, equal at the known terms
in the two runs. This is the premise `resh` of `sliceErrOf_next_eq`. -/
private theorem sliceReshareErrEq_of_round [CharP E 2] (N j : ℕ) (τ : List E) {α σ : Type}
    (stL stR : C.Party → Option (SliceEntry C P E)) (lbl : SliceEntry C P E → ℕ) (ρ : ℕ)
    (g : SliceEntry C P E → PrssOutput C E → Mail C E → Option α) (cL cR : World hs C)
    (selfL : ∀ i a, stL i = some a → a.1.ctx.self = i)
    (selfR : ∀ i b, stR i = some b → b.1.ctx.self = i)
    (live : ∀ i, (stL i).isSome = (stR i).isSome)
    (x y : (C.Party → Option (PrssOutput C E)) × World hs C)
    (mid : ReshareMid K R stL stR (fun e => e.1.ctx) (sliceVal K N j) 2 ρ cL cR x y)
    (δ : KeyName C → ℕ → E) (hδ : ∀ n, ¬ Hidden R.D n → δ n = fun _ => 0)
    (shift : ∀ i rL rR, i ∉ R.D.1 → x.1 i = some rL → y.1 i = some rR →
      (∀ T, ∀ k < 2, rL.1 T k = rR.1 T k + if i ∈ C.holders T then δ (.term T) k else 0) ∧
      ∀ j (h : i ≠ j), ∀ k < 2, rL.2 j k = rR.2 j k + δ (.pair (C.pairOf i j h)) k)
    (sent : C.Party → C.Party → Option (Msg E))
    (ctx' : α → Context C) (out : α → Shares C E)
    (hg : ∀ e r inbox z, g e r inbox = some z →
      ctx' z = e.1.ctx ∧ out z = reshareZ (hiddenHash real R.D) K e.1.ctx (sliceVal K N j e) 2 r inbox)
    (liveRound : ∀ i, (roundState R.D (reshareLoc K R real (fun e => e.1.ctx) lbl 2)
      (reshareMsg K R real (fun e => e.1.ctx) (sliceVal K N j) 2) g stL x.1 sent i).isSome =
        (roundState R.D (reshareLoc K R real (fun e => e.1.ctx) lbl 2)
          (reshareMsg K R real (fun e => e.1.ctx) (sliceVal K N j) 2) g stR y.1 sent i).isSome)
    (cL₀ : Cut C P (World hs C) σ)
    (coinL : (∀ i, i ∉ R.D.1 → (roundState R.D (reshareLoc K R real (fun e => e.1.ctx) lbl 2)
      (reshareMsg K R real (fun e => e.1.ctx) (sliceVal K N j) 2) g stL x.1 sent i).isSome) →
      ∀ i e, i ∉ R.D.1 → stL i = some e → e.2.1 = τ)
    (coinR : (∀ i, i ∉ R.D.1 → (roundState R.D (reshareLoc K R real (fun e => e.1.ctx) lbl 2)
      (reshareMsg K R real (fun e => e.1.ctx) (sliceVal K N j) 2) g stL x.1 sent i).isSome) →
      ∀ i e, i ∉ R.D.1 → stR i = some e → e.2.1 = τ)
    (vec : (∀ i, i ∉ R.D.1 → (roundState R.D (reshareLoc K R real (fun e => e.1.ctx) lbl 2)
      (reshareMsg K R real (fun e => e.1.ctx) (sliceVal K N j) 2) g stL x.1 sent i).isSome) →
      NoSplit cL₀.1.2 → ∃ X Y X' Y' : Shares C E,
      (∀ i e, i ∉ R.D.1 → stL i = some e → ∀ T, i ∈ C.holders T →
        e.2.2.1.1 T = X T ∧ e.2.2.1.2.1 T = Y T) ∧
      (∀ i e, i ∉ R.D.1 → stR i = some e → ∀ T, i ∈ C.holders T →
        e.2.2.1.1 T = X' T ∧ e.2.2.1.2.1 T = Y' T) ∧
      ∀ T, KnownTo R.D.1 T → X T = X' T ∧ Y T = Y' T) :
    ReshareErrEq K R ctx' out
      (sliceProd N j τ (fun k => honestValue K R fun i => (stL i).map fun e => conv K e.1.ctx e.2.2.1.1 k)
        (fun k => honestValue K R fun i => (stL i).map fun e => conv K e.1.ctx e.2.2.1.2.1 k))
      (sliceProd N j τ (fun k => honestValue K R fun i => (stR i).map fun e => conv K e.1.ctx e.2.2.1.1 k)
        (fun k => honestValue K R fun i => (stR i).map fun e => conv K e.1.ctx e.2.2.1.2.1 k)) cL₀
      (roundState R.D (reshareLoc K R real (fun e => e.1.ctx) lbl 2)
        (reshareMsg K R real (fun e => e.1.ctx) (sliceVal K N j) 2) g stL x.1 sent)
      (roundState R.D (reshareLoc K R real (fun e => e.1.ctx) lbl 2)
        (reshareMsg K R real (fun e => e.1.ctx) (sliceVal K N j) 2) g stR y.1 sent) := by
  intro allPost hn k hk
  have base := reshareErrEq_of_round K R real stL stR (fun e => e.1.ctx) lbl (sliceVal K N j) ρ g
    cL cR selfL selfR live x y mid δ hδ shift sent ctx' out hg liveRound cL₀ allPost hn k hk
  have allL : ∀ i, i ∉ R.D.1 → (stL i).isSome := fun i hi => by
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (allPost i hi)
    obtain ⟨e, -, he, -⟩ := reshareState_some K R real _ _ _ 2 g stL x.1 sent i z hz
    simp [he]
  have allR : ∀ i, i ∉ R.D.1 → (stR i).isSome := fun i hi => by rw [← live i]; exact allL i hi
  obtain ⟨X, Y, X', Y', hx, hx', knownXY⟩ := vec allPost hn
  let ctxL : C.Party → Context C := fun i => ((stL i).map (·.1.ctx)).getD (localContext i)
  let ctxR : C.Party → Context C := fun i => ((stR i).map (·.1.ctx)).getD (localContext i)
  have sL : ∀ i, (ctxL i).self = i := fun i => by
    cases ha : stL i with
    | none => simp [ctxL, ha, localContext]
    | some a => simp only [ctxL, ha, Option.map_some, Option.getD_some]; exact selfL i a ha
  have sR : ∀ i, (ctxR i).self = i := fun i => by
    cases hb : stR i with
    | none => simp [ctxR, hb, localContext]
    | some b => simp only [ctxR, hb, Option.map_some, Option.getD_some]; exact selfR i b hb
  let xv : C.Party → Shares C E := fun i => ((stL i).map (·.2.2.1.1)).getD X
  let yv : C.Party → Shares C E := fun i => ((stL i).map (·.2.2.1.2.1)).getD Y
  let xv' : C.Party → Shares C E := fun i => ((stR i).map (·.2.2.1.1)).getD X'
  let yv' : C.Party → Shares C E := fun i => ((stR i).map (·.2.2.1.2.1)).getD Y'
  let cv : C.Party → E := fun i => ((stL i).map (·.2.2.1.2.2)).getD 0
  let cv' : C.Party → E := fun i => ((stR i).map (·.2.2.1.2.2)).getD 0
  have hxv : ∀ i T, i ∉ R.D.1 → i ∈ C.holders T → xv i T = X T ∧ yv i T = Y T := fun i T hi hT => by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (allL i hi)
    simp only [xv, yv, ha, Option.map_some, Option.getD_some]
    exact hx i a hi ha T hT
  have hxv' : ∀ i T, i ∉ R.D.1 → i ∈ C.holders T → xv' i T = X' T ∧ yv' i T = Y' T :=
    fun i T hi hT => by
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (allR i hi)
      simp only [xv', yv', hb, Option.map_some, Option.getD_some]
      exact hx' i b hi hb T hT
  have prods := honest_sliceProducts_sub K R N j τ ctxL ctxR sL sR xv yv xv' yv' X Y X' Y' cv cv'
    hxv hxv' knownXY k hk
  have sumL : ∑ i ∈ univ.filter (· ∉ R.D.1), ((stL i).map (sliceVal K N j · k)).getD 0 =
      ∑ i ∈ univ.filter (· ∉ R.D.1), productValues K (ctxL i)
        (sliceProducts N τ j (xv i, yv i, cv i)) k :=
    Finset.sum_congr rfl fun i hi => by
      have hi' := (Finset.mem_filter.1 hi).2
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (allL i hi')
      simp only [ctxL, xv, yv, cv, ha, Option.map_some, Option.getD_some, sliceVal,
        coinL allPost i a hi' ha]
  have sumR : ∑ i ∈ univ.filter (· ∉ R.D.1), ((stR i).map (sliceVal K N j · k)).getD 0 =
      ∑ i ∈ univ.filter (· ∉ R.D.1), productValues K (ctxR i)
        (sliceProducts N τ j (xv' i, yv' i, cv' i)) k :=
    Finset.sum_congr rfl fun i hi => by
      have hi' := (Finset.mem_filter.1 hi).2
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (allR i hi')
      simp only [ctxR, xv', yv', cv', hb, Option.map_some, Option.getD_some, sliceVal,
        coinR allPost i b hi' hb]
  have vX := honestValue_conv_eq K R stL (fun e => e.1.ctx) selfL allL (·.2.2.1.1) X
    (fun i a hi ha T hT => (hx i a hi ha T hT).1)
  have vY := honestValue_conv_eq K R stL (fun e => e.1.ctx) selfL allL (·.2.2.1.2.1) Y
    (fun i a hi ha T hT => (hx i a hi ha T hT).2)
  have vX' := honestValue_conv_eq K R stR (fun e => e.1.ctx) selfR allR (·.2.2.1.1) X'
    (fun i a hi ha T hT => (hx' i a hi ha T hT).1)
  have vY' := honestValue_conv_eq K R stR (fun e => e.1.ctx) selfR allR (·.2.2.1.2.1) Y'
    (fun i a hi ha T hT => (hx' i a hi ha T hT).2)
  simp only [vX, vY, vX', vY']
  beta_reduce at base
  rw [sumL, sumR] at base
  linear_combination base + prods

end ErrEq

/-- The draws of the reshare of each slice step keep `ReshareMid` and a shift of the hidden draws
with no error. -/
def SliceReshareDraws (P : Type) : Prop :=
  ∀ R : Run C P, R.Proper → ∀ (s : Sym) (pre : Program P),
    pre ++ [.check] <+: R.program → pre.symFrom Sym.start = some s →
    s.stage = .rerandomized → ∀ net₀ : NetAdversary hs C E,
      ∀ j < sliceBits, ∀ xL xR : (net₀.State × (C.Party → Option (SliceEntry C P E))) × World hs C,
        SliceInv real K R pre s s.tupleBits j xL xR →
        Transports 0 (fun x y => ReshareMid K R xL.1.2 xR.1.2 (fun e => e.1.ctx)
            (sliceVal K s.tupleBits j) 2 (R.label pre + 1 + 2 * j) xL.2 xR.2 x y ∧
            ∃ δ, ReshareShift R δ 2 x y)
          ((OverPermutation.sequenceFin (roundLocal worldRoles R.D (fun i =>
            (xL.1.2 i).map (reshareLoc K R real (fun e => e.1.ctx) (fun e => e.2.2.2.label) 2))) :
              StateT (World hs C) ProbComp (C.Party → Option (PrssOutput C E))).run xL.2)
          ((OverPermutation.sequenceFin (roundLocal worldRoles R.D (fun i =>
            (xR.1.2 i).map (reshareLoc K R real (fun e => e.1.ctx) (fun e => e.2.2.2.label) 2))) :
              StateT (World hs C) ProbComp (C.Party → Option (PrssOutput C E))).run xR.2)

omit [Fintype E] in
/-- The relation after the reshare of slice step `j` from a coupling of the draws that keeps
`ReshareMid` and a shift of the hidden draws, for each list of messages of the coalition. -/
theorem sliceReshare_after (R : Run C P) (s : Sym) (pre : Program P) (net₀ : NetAdversary hs C E)
    (j : ℕ) (xL xR : (net₀.State × (C.Party → Option (SliceEntry C P E))) × World hs C)
    (inv : SliceInv real K R pre s s.tupleBits j xL xR)
    (x y : (C.Party → Option (PrssOutput C E)) × World hs C)
    (m : ReshareMid K R xL.1.2 xR.1.2 (fun e => e.1.ctx) (sliceVal K s.tupleBits j) 2
      (R.label pre + 1 + 2 * j) xL.2 xR.2 x y)
    (δ : KeyName C → ℕ → E) (hδ : ∀ n, ¬ Hidden R.D n → δ n = fun _ => 0)
    (shiftD : ∀ i rL rR, i ∉ R.D.1 → x.1 i = some rL → y.1 i = some rR →
      (∀ T, ∀ g < 2, rL.1 T g = rR.1 T g + if i ∈ C.holders T then δ (.term T) g else 0) ∧
      ∀ j (h : i ≠ j), ∀ g < 2, rL.2 j g = rR.2 j g + δ (.pair (C.pairOf i j h)) g)
    (state' : net₀.State) (sent : C.Party → C.Party → Option (Msg E)) (h' : _)
    (hle' : x.2.1 ≤ h') :
    SliceMid real K R pre s s.tupleBits j
      ((state', roundState R.D (reshareLoc K R real (fun e => e.1.ctx) (fun e => e.2.2.2.label) 2)
          (reshareMsg K R real (fun e => e.1.ctx) (sliceVal K s.tupleBits j) 2)
          (sliceReshareRest K (hiddenHash real R.D) s.tupleBits j) xL.1.2 x.1 sent), (h', x.2.2))
      ((state', roundState R.D (reshareLoc K R real (fun e => e.1.ctx) (fun e => e.2.2.2.label) 2)
          (reshareMsg K R real (fun e => e.1.ctx) (sliceVal K s.tupleBits j) 2)
          (sliceReshareRest K (hiddenHash real R.D) s.tupleBits j) xR.1.2 y.1 sent), (h', y.2.2)) := by
  obtain ⟨cL₀, cR₀, frame, coins, coinsL, coinsR, agreeL, agreeR, known, claimPre, soundR,
    errEq⟩ := inv
  set N := s.tupleBits
  set ρ := R.label pre + 1 + 2 * j with hρ
  set H := hiddenHash real R.D
  have selfL : ∀ i a, xL.1.2 i = some a → (a.1.ctx).self = i := fun i a ha => by
    rw [(frame.before.scheduleL i a.1 (frame.stateL i a ha)).1]
    rfl
  have selfR : ∀ i b, xR.1.2 i = some b → (b.1.ctx).self = i := fun i b hb => by
    rw [(frame.before.scheduleR i b.1 (frame.stateR i b hb)).1]
    rfl
  have bnd : s.tupleCounts.sum + elementBits * (2 * j) + 2 * elementBits ≤
      s.tupleCounts.sum + elementBits * (2 * j + 2) := le_of_eq (by ring)
  have grows : ∀ (c w : World hs C), c ≤ w → w.1 ≤ h' → c ≤ (h', w.2) := fun c w hcw hw =>
    Prod.le_def.2 ⟨(Prod.le_def.1 hcw).1.trans hw, (Prod.le_def.1 hcw).2⟩
  have shape : ∀ (st : C.Party → Option (SliceEntry C P E))
      (rs : C.Party → Option (PrssOutput C E)) (i : C.Party) (e' : SliceEntry C P E × Shares C E),
      roundState R.D (reshareLoc K R real (fun e => e.1.ctx) (fun e => e.2.2.2.label) 2)
        (reshareMsg K R real (fun e => e.1.ctx) (sliceVal K N j) 2) (sliceReshareRest K H N j)
        st rs sent i = some e' →
      ∃ e r, st i = some e ∧ rs i = some r ∧ i ∉ R.D.1 ∧
        (∀ k, Msg.isAbort (reshareInbox K R real (fun e => e.1.ctx) (fun e => e.2.2.2.label)
          (sliceVal K N j) 2 (sliceReshareRest K H N j) st rs sent i k) = false) ∧
        e'.1 = (e.1, e.2.1, e.2.2.1, reshareRun H K e.1.ctx 2 e'.2 e.2.2.2) ∧
        e'.2 = reshareZ H K e.1.ctx (sliceVal K N j e) 2 r
          (reshareInbox K R real (fun e => e.1.ctx) (fun e => e.2.2.2.label)
            (sliceVal K N j) 2 (sliceReshareRest K H N j) st rs sent i) := by
    intro st rs i e' h
    obtain ⟨e, r, he, hr, hi, ab, hp⟩ := reshareState_some K R real _ _ _ 2 _ st rs sent i e' h
    obtain rfl := (Option.some.inj hp).symm
    exact ⟨e, r, he, hr, hi, ab, rfl, rfl⟩
  have hrsL : ∀ k r, x.1 k = some r → ∃ a, xL.1.2 k = some a := fun k r hr => by
    cases ha : xL.1.2 k with
    | none => rw [(m.1 k).1.2 (Or.inr ha)] at hr; cases hr
    | some a => exact ⟨a, rfl⟩
  have hrsR : ∀ k r, y.1 k = some r → ∃ b, xR.1.2 k = some b := fun k r hr => by
    have hx : x.1 k ≠ none := fun e => by rw [(m.1 k).2.2 e] at hr; cases hr
    obtain ⟨r', hr'⟩ := Option.ne_none_iff_exists'.1 hx
    obtain ⟨a, ha⟩ := hrsL k r' hr'
    have hl := frame.live k
    rw [ha] at hl
    exact Option.isSome_iff_exists.1 hl.symm
  have outs : ReshareOuts R (·.2)
      (roundState R.D (reshareLoc K R real (fun e => e.1.ctx) (fun e => e.2.2.2.label) 2)
        (reshareMsg K R real (fun e => e.1.ctx) (sliceVal K N j) 2) (sliceReshareRest K H N j)
        xL.1.2 x.1 sent)
      (roundState R.D (reshareLoc K R real (fun e => e.1.ctx) (fun e => e.2.2.2.label) 2)
        (reshareMsg K R real (fun e => e.1.ctx) (sliceVal K N j) 2) (sliceReshareRest K H N j)
        xR.1.2 y.1 sent) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i a b ha hb T hT k hk
      obtain ⟨ea, ra, hea, hra, -, -, -, ha2⟩ := shape _ _ i a ha
      obtain ⟨eb, rb, heb, hrb, -, -, -, hb2⟩ := shape _ _ i b hb
      dsimp only
      rw [ha2, hb2]
      exact reshareZ_known K R real xL.1.2 xR.1.2 _ _ _ 2 ρ _ xL.2 xR.2 selfL selfR frame.live
        x y m sent i ea eb ra rb hea heb hra hrb T hT k hk
    · intro i i' a b ha hb T hT hi hi' k hk
      obtain ⟨ea, ra, hea, hra, hiD, ab, -, ha2⟩ := shape _ _ i a ha
      obtain ⟨eb, rb, heb, hrb, hiD', ab', -, hb2⟩ := shape _ _ i' b hb
      dsimp only
      rw [ha2, hb2]
      exact reshareZ_lacked K R real xL.1.2 _ _ _ 2 _ selfL x.1 hrsL m.2.2.1 sent i i' ea eb ra rb
        hea heb hra hrb hiD hiD' ab ab' T hT hi hi' k hk
    · intro i i' a b ha hb T hT hi hi' k hk
      obtain ⟨ea, ra, hea, hra, hiD, ab, -, ha2⟩ := shape _ _ i a ha
      obtain ⟨eb, rb, heb, hrb, hiD', ab', -, hb2⟩ := shape _ _ i' b hb
      dsimp only
      rw [ha2, hb2]
      exact reshareZ_lacked K R real xR.1.2 _ _ _ 2 _ selfR y.1 hrsR m.2.2.2.1 sent i i' ea eb ra rb
        hea heb hra hrb hiD hiD' ab ab' T hT hi hi' k hk
  refine ⟨cL₀, cR₀, reshareFrame_next K R real _ _ 2 frame _ _ (·.2) rfl bnd rfl
      (reshareState_live K R real xL.1.2 xR.1.2 _ _ _ 2 ρ _ xL.2 xR.2 frame.live x y m sent
        (fun _ _ _ => rfl))
      rfl (grows xL.2 x.2 m.2.2.2.2.2.1 hle')
      (grows xR.2 y.2 m.2.2.2.2.2.2.1 (m.2.2.2.2.1 ▸ hle'))
      (freshFrom_succ R ρ xL.2 (h', x.2.2) frame.freshL m.2.2.2.2.2.2.2.1)
      (freshFrom_succ R ρ xR.2 (h', y.2.2) frame.freshR m.2.2.2.2.2.2.2.2)
      (fun i e' h => by
        obtain ⟨e, -, he, -, -, -, h1, -⟩ := shape _ _ i e' h
        exact ⟨e, he, by rw [h1], by rw [h1]⟩)
      (fun i e' h => by
        obtain ⟨e, -, he, -, -, -, h1, -⟩ := shape _ _ i e' h
        exact ⟨e, he, by rw [h1], by rw [h1]⟩) (fun i a b ha hb T hT _ => outs.1 i a b ha hb T hT)
      outs.2.1 outs.2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, outs, ?_, ?_, ?_⟩
  · intro i a b ha hb
    obtain ⟨ea, -, hea, -, -, -, ha1, -⟩ := shape _ _ i a ha
    obtain ⟨eb, -, heb, -, -, -, hb1, -⟩ := shape _ _ i b hb
    rw [ha1, hb1]
    exact coins i ea eb hea heb
  · refine ⟨fun i e h => ?_, fun all => ?_⟩
    · simp only [fstCut, Option.map_eq_some_iff] at h
      obtain ⟨a, ha, rfl⟩ := h
      obtain ⟨ea, -, hea, -, -, -, ha1, -⟩ := shape _ _ i a ha
      rw [ha1]
      exact coinsL.1 i ea hea
    · obtain ⟨τ, hτ⟩ := coinsL.2 fun i hi => by
        obtain ⟨e', he'⟩ := Option.isSome_iff_exists.1 (all i hi)
        simp only [fstCut, Option.map_eq_some_iff] at he'
        obtain ⟨a, ha, -⟩ := he'
        obtain ⟨ea, -, hea, -⟩ := shape _ _ i a ha
        simp [hea]
      refine ⟨τ, fun i e h => ?_⟩
      simp only [fstCut, Option.map_eq_some_iff] at h
      obtain ⟨a, ha, rfl⟩ := h
      obtain ⟨ea, -, hea, -, -, -, ha1, -⟩ := shape _ _ i a ha
      rw [ha1]
      exact hτ i ea hea
  · refine ⟨fun i e h => ?_, fun all => ?_⟩
    · simp only [fstCut, Option.map_eq_some_iff] at h
      obtain ⟨a, ha, rfl⟩ := h
      obtain ⟨ea, -, hea, -, -, -, ha1, -⟩ := shape _ _ i a ha
      rw [ha1]
      exact coinsR.1 i ea hea
    · obtain ⟨τ, hτ⟩ := coinsR.2 fun i hi => by
        obtain ⟨e', he'⟩ := Option.isSome_iff_exists.1 (all i hi)
        simp only [fstCut, Option.map_eq_some_iff] at he'
        obtain ⟨a, ha, -⟩ := he'
        obtain ⟨ea, -, hea, -⟩ := shape _ _ i a ha
        simp [hea]
      refine ⟨τ, fun i e h => ?_⟩
      simp only [fstCut, Option.map_eq_some_iff] at h
      obtain ⟨a, ha, rfl⟩ := h
      obtain ⟨ea, -, hea, -, -, -, ha1, -⟩ := shape _ _ i a ha
      rw [ha1]
      exact hτ i ea hea
  · intro all i i' a b ha hb T hT hi hi'
    simp only [fstCut, Option.map_eq_some_iff] at ha hb
    obtain ⟨a, ha, rfl⟩ := ha
    obtain ⟨b, hb, rfl⟩ := hb
    obtain ⟨ea, -, hea, -, -, -, ha1, -⟩ := shape _ _ i a ha
    obtain ⟨eb, -, heb, -, -, -, hb1, -⟩ := shape _ _ i' b hb
    rw [ha1, hb1]
    refine agreeL (fun k hk => ?_) i i' ea eb hea heb T hT hi hi'
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.1 (all k hk)
    simp only [fstCut, Option.map_eq_some_iff] at he'
    obtain ⟨c, hc, -⟩ := he'
    obtain ⟨ec, -, hec, -⟩ := shape _ _ k c hc
    simp [hec]
  · intro all i i' a b ha hb T hT hi hi'
    simp only [fstCut, Option.map_eq_some_iff] at ha hb
    obtain ⟨a, ha, rfl⟩ := ha
    obtain ⟨b, hb, rfl⟩ := hb
    obtain ⟨ea, -, hea, -, -, -, ha1, -⟩ := shape _ _ i a ha
    obtain ⟨eb, -, heb, -, -, -, hb1, -⟩ := shape _ _ i' b hb
    rw [ha1, hb1]
    refine agreeR (fun k hk => ?_) i i' ea eb hea heb T hT hi hi'
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.1 (all k hk)
    simp only [fstCut, Option.map_eq_some_iff] at he'
    obtain ⟨c, hc, -⟩ := he'
    obtain ⟨ec, -, hec, -⟩ := shape _ _ k c hc
    simp [hec]
  · intro i a b ha hb T hT
    obtain ⟨ea, -, hea, -, -, -, ha1, -⟩ := shape _ _ i a ha
    obtain ⟨eb, -, heb, -, -, -, hb1, -⟩ := shape _ _ i b hb
    rw [ha1, hb1]
    exact known i ea eb hea heb T hT
  · obtain ⟨W, W', agreeW, preW⟩ := claimPre
    refine ⟨W, W', fun all => agreeW fun k hk => ?_, fun i a b ha hb => ?_⟩
    · obtain ⟨e', he'⟩ := Option.isSome_iff_exists.1 (all k hk)
      obtain ⟨e, -, he, -⟩ := shape _ _ k e' he'
      simp [he]
    · obtain ⟨ea, -, hea, -, -, -, ha1, -⟩ := shape _ _ i a ha
      obtain ⟨eb, -, heb, -, -, -, hb1, -⟩ := shape _ _ i b hb
      dsimp only
      rw [ha1, hb1]
      exact preW i ea eb hea heb
  · set stR' := roundState R.D (reshareLoc K R real (fun e => e.1.ctx) (fun e => e.2.2.2.label) 2)
      (reshareMsg K R real (fun e => e.1.ctx) (sliceVal K N j) 2) (sliceReshareRest K H N j)
      xR.1.2 y.1 sent with hstR'
    have back : ∀ i b, stR' i = some b → ∃ e, xR.1.2 i = some e ∧ i ∉ R.D.1 ∧
        b.1 = (e.1, e.2.1, e.2.2.1, b.1.2.2.2) := fun i b hb => by
      obtain ⟨e, -, he, -, hi, -, h1, -⟩ := shape _ _ i b hb
      exact ⟨e, he, hi, by rw [h1]⟩
    refine sliceSound_congr K R N j cR₀ _ xR (fun all β F i => ?_) soundR
    by_cases hi : i ∈ R.D.1
    · rw [frame.corruptR real R pre s (liftNet net₀) i hi]
      cases hb : stR' i with
      | none => simp [fstCut, hb]
      | some b =>
        obtain ⟨_, _, hiD, _⟩ := back i b hb
        exact absurd hi hiD
    · cases hb : stR' i with
      | none =>
        have := all i hi
        simp [fstCut, hb] at this
      | some b =>
        obtain ⟨e, he, -, h1⟩ := back i b hb
        simp only [fstCut, hb, he, Option.map_some]
        rw [h1]
  · have liveRound := reshareState_live K R real xL.1.2 xR.1.2 (fun e => e.1.ctx)
      (fun e => e.2.2.2.label) (sliceVal K N j) 2 ρ (sliceReshareRest K H N j) xL.2 xR.2
      frame.live x y m sent (fun _ _ _ => rfl)
    have fields : ∀ (st : C.Party → Option (SliceEntry C P E))
        (rs : C.Party → Option (PrssOutput C E)), (∀ i, i ∈ R.D.1 → st i = none) →
        (∀ i, i ∉ R.D.1 → (roundState R.D (reshareLoc K R real (fun e => e.1.ctx)
          (fun e => e.2.2.2.label) 2) (reshareMsg K R real (fun e => e.1.ctx) (sliceVal K N j) 2)
          (sliceReshareRest K H N j) st rs sent i).isSome) →
        ∀ {β : Type} (F : ExecState C P × List E × (Shares C E × Shares C E × E) → β) (i : C.Party),
        ((roundState R.D (reshareLoc K R real (fun e => e.1.ctx) (fun e => e.2.2.2.label) 2)
          (reshareMsg K R real (fun e => e.1.ctx) (sliceVal K N j) 2) (sliceReshareRest K H N j)
          st rs sent i).map Prod.fst).map (fun e => F (e.1, e.2.1, e.2.2.1)) =
          (st i).map (fun e => F (e.1, e.2.1, e.2.2.1)) := by
      intro st rs cor allP β F i
      by_cases hi : i ∈ R.D.1
      · rw [cor i hi]
        cases hb : roundState R.D (reshareLoc K R real (fun e => e.1.ctx) (fun e => e.2.2.2.label) 2)
          (reshareMsg K R real (fun e => e.1.ctx) (sliceVal K N j) 2) (sliceReshareRest K H N j)
          st rs sent i with
        | none => rfl
        | some b =>
          obtain ⟨e, -, -, -, hiD, -⟩ := shape st rs i b hb
          exact absurd hi hiD
      · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (allP i hi)
        obtain ⟨e, -, he, -, -, -, h1, -⟩ := shape st rs i b hb
        rw [hb, he]
        simp only [Option.map_some, h1]
    refine sliceErrEq_congr K R N j cL₀ _ _ xL xR (fun allP β F i => ?_) (fun allP β F i => ?_)
      errEq
    · exact fields xL.1.2 x.1 (frame.corruptL real R pre s (liftNet net₀))
        (fun i hi => by simpa [fstCut] using allP i hi) F i
    · exact fields xR.1.2 y.1 (frame.corruptR real R pre s (liftNet net₀))
        (fun i hi => by rw [← liveRound i]; simpa [fstCut] using allP i hi) F i
  · intro τ hτ
    let : CharP E 2 := ThresholdLeanXmss.Dkg.charTwo
    have liveRound := reshareState_live K R real xL.1.2 xR.1.2 (fun e => e.1.ctx)
      (fun e => e.2.2.2.label) (sliceVal K N j) 2 ρ (sliceReshareRest K H N j) xL.2 xR.2
      frame.live x y m sent (fun _ _ _ => rfl)
    have preLive : ∀ (st : C.Party → Option (SliceEntry C P E))
        (rs : C.Party → Option (PrssOutput C E)),
        (∀ i, i ∉ R.D.1 → (roundState R.D (reshareLoc K R real (fun e => e.1.ctx)
          (fun e => e.2.2.2.label) 2) (reshareMsg K R real (fun e => e.1.ctx) (sliceVal K N j) 2)
          (sliceReshareRest K H N j) st rs sent i).isSome) → ∀ i, i ∉ R.D.1 → (st i).isSome :=
      fun st rs allP i hi => by
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (allP i hi)
        obtain ⟨e, -, he, -⟩ := shape st rs i b hb
        simp [he]
    have hv : ∀ (st : C.Party → Option (SliceEntry C P E))
        (rs : C.Party → Option (PrssOutput C E)),
        (∀ i, i ∉ R.D.1 → (roundState R.D (reshareLoc K R real (fun e => e.1.ctx)
          (fun e => e.2.2.2.label) 2) (reshareMsg K R real (fun e => e.1.ctx) (sliceVal K N j) 2)
          (sliceReshareRest K H N j) st rs sent i).isSome) →
        ∀ f : ExecState C P → Shares C E × Shares C E × E → E,
        (honestValue K R fun i => (roundState R.D (reshareLoc K R real (fun e => e.1.ctx)
          (fun e => e.2.2.2.label) 2) (reshareMsg K R real (fun e => e.1.ctx) (sliceVal K N j) 2)
          (sliceReshareRest K H N j) st rs sent i).map fun a => f a.1.1 a.1.2.2.1) =
          honestValue K R fun i => (st i).map fun e => f e.1 e.2.2.1 := by
      intro st rs allP f
      unfold honestValue
      exact interpolate_congr_honest K R.D.1 _ _ (fun i hi => by
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (allP i hi)
        obtain ⟨e, -, he, -, -, -, h1, -⟩ := shape st rs i b hb
        simp only [hb, he, Option.map_some, Option.getD_some, h1]) 0
    have coinL : ∀ (allP : ∀ i, i ∉ R.D.1 → (roundState R.D (reshareLoc K R real (fun e => e.1.ctx)
          (fun e => e.2.2.2.label) 2) (reshareMsg K R real (fun e => e.1.ctx) (sliceVal K N j) 2)
          (sliceReshareRest K H N j) xL.1.2 x.1 sent i).isSome),
        ∀ i e, i ∉ R.D.1 → xL.1.2 i = some e → e.2.1 = τ := fun allP i e hi he => by
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (allP i hi)
      obtain ⟨e2, -, he2, -, -, -, h1, -⟩ := shape _ _ i a ha
      rw [he] at he2
      cases he2
      have t := hτ i a ha
      rw [h1] at t
      exact t
    refine fun allPost hn k hk => ?_
    have allL := preLive xL.1.2 x.1 allPost
    have allR : ∀ i, i ∉ R.D.1 → (xR.1.2 i).isSome := fun i hi => by
      rw [← frame.live i]; exact allL i hi
    have allPostR : ∀ i, i ∉ R.D.1 → (roundState R.D (reshareLoc K R real (fun e => e.1.ctx)
        (fun e => e.2.2.2.label) 2) (reshareMsg K R real (fun e => e.1.ctx) (sliceVal K N j) 2)
        (sliceReshareRest K H N j) xR.1.2 y.1 sent i).isSome := fun i hi => by
      rw [← liveRound i]; exact allPost i hi
    have part1 := (errEq allL hn).1
    have base := sliceReshareErrEq_of_round K real R N j τ xL.1.2 xR.1.2 (fun e => e.2.2.2.label) ρ
      (sliceReshareRest K H N j) xL.2 xR.2 selfL selfR frame.live x y m δ hδ shiftD sent
      (fun z => z.1.1.ctx) (·.2) (sliceReshareRest_out K real R N j) liveRound cL₀ coinL
      (fun allP i b hi hb => by
        have hl := frame.live i
        rw [hb] at hl
        obtain ⟨e, he⟩ : ∃ e, xL.1.2 i = some e := Option.isSome_iff_exists.1 (by rw [hl]; rfl)
        rw [← coins i e b he hb]
        exact coinL allP i e hi he)
      (fun allP hn' => vec_of_agree R xL.1.2 xR.1.2 (·.2.2.1.1) (·.2.2.1.2.1)
        (preLive xL.1.2 x.1 allP) frame.live
        (fun i i' a b ha hb T hi hi' hT hT' => by
          by_cases hK : KnownTo R.D.1 T
          · exact (errEq (preLive xL.1.2 x.1 allP) hn').1 i i' a b ha hb T hK hT hT'
          · exact agreeL (preLive xL.1.2 x.1 allP) i i' a b ha hb T hK hT hT')
        (fun i i' a b ha hb T hi hi' hT hT' => by
          have allR' : ∀ l, l ∉ R.D.1 → (xR.1.2 l).isSome := fun l hl => by
            rw [← frame.live l]; exact preLive xL.1.2 x.1 allP l hl
          by_cases hK : KnownTo R.D.1 T
          · obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.1 (preLive xL.1.2 x.1 allP i hi)
            obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 (preLive xL.1.2 x.1 allP i' hi')
            obtain ⟨k1, k2⟩ := known i a' a ha' ha T hK
            obtain ⟨l1, l2⟩ := known i' b' b hb' hb T hK
            obtain ⟨p1, p2⟩ := (errEq (preLive xL.1.2 x.1 allP) hn').1 i i' a' b' ha' hb' T hK hT hT'
            exact ⟨k1.symm.trans (p1.trans l1), k2.symm.trans (p2.trans l2)⟩
          · exact agreeR allR' i i' a b ha hb T hK hT hT')
        (fun i a b ha hb T hK => known i a b ha hb T hK))
    have b := base allPost hn k hk
    have e1 := funext fun k' => hv xL.1.2 x.1 allPost (fun st v => conv K st.ctx v.1 k')
    have e2 := funext fun k' => hv xL.1.2 x.1 allPost (fun st v => conv K st.ctx v.2.1 k')
    have e3 := funext fun k' => hv xR.1.2 y.1 allPostR (fun st v => conv K st.ctx v.1 k')
    have e4 := funext fun k' => hv xR.1.2 y.1 allPostR (fun st v => conv K st.ctx v.2.1 k')
    beta_reduce at e1 e2 e3 e4
    dsimp only
    rw [e1, e2, e3, e4]
    exact b

omit [Fintype E] in
/-- `SliceReshareStep` from the coupling of the draws. -/
theorem sliceReshareStep_of_draws (draws : SliceReshareDraws K real P) :
    SliceReshareStep real K P := by
  intro R proper s pre path hsym hst net₀ j hj xL xR inv
  have hdraws := draws R proper s pre path hsym hst net₀ j hj xL xR inv
  obtain ⟨cL₀, cR₀, frame, coins, coinsL, coinsR, agreeL, agreeR, known, claimPre, soundR,
    errEq⟩ := id inv
  set N := s.tupleBits
  set ρ := R.label pre + 1 + 2 * j with hρ
  set H := hiddenHash real R.D
  have selfL : ∀ i a, xL.1.2 i = some a → (a.1.ctx).self = i := fun i a ha => by
    rw [(frame.before.scheduleL i a.1 (frame.stateL i a ha)).1]
    rfl
  have selfR : ∀ i b, xR.1.2 i = some b → (b.1.ctx).self = i := fun i b hb => by
    rw [(frame.before.scheduleR i b.1 (frame.stateR i b hb)).1]
    rfl
  have bnd : s.tupleCounts.sum + elementBits * (2 * j) + 2 * elementBits ≤
      s.tupleCounts.sum + elementBits * (2 * j + 2) := le_of_eq (by ring)
  refine reshareRound_of_mid K R real net₀ xL xR (fun e => e.1.ctx) (fun e => e.2.2.2.label)
    (sliceVal K N j) ρ 2 (sliceReshareRest K H N j) (sliceReshareAt H K N j)
    (fun e => sliceReshareAt_oneRound K H N j e) frame.adversary frame.live selfL selfR _ (fun _ _ h => h.1) hdraws 0
    _ (fun _ => False)
    (le_of_eq ((prEvent_eq_zero_iff _ _).2 fun _ _ h => h)) ?_ ?_
  · intro x y m _ _
    obtain ⟨m, -⟩ := m
    refine ⟨cL₀, cR₀, reshareFrame_next K R real _ _ 2 frame _ _ (·.2) rfl bnd rfl (fun _ => rfl)
        m.2.2.2.2.1 m.2.2.2.2.2.1 m.2.2.2.2.2.2.1
        (freshFrom_succ R ρ xL.2 x.2 frame.freshL m.2.2.2.2.2.2.2.1)
        (freshFrom_succ R ρ xR.2 y.2 frame.freshR m.2.2.2.2.2.2.2.2)
        (fun i e h => by simp at h) (fun i e h => by simp at h)
        (fun i a b h => by simp at h) (fun i i' a b h => by simp at h)
        (fun i i' a b h => by simp at h),
      fun i a b h => by simp at h,
      ⟨fun i e h => by simp [fstCut] at h, fun _ => ⟨[], fun i e h => by simp [fstCut] at h⟩⟩,
      ⟨fun i e h => by simp [fstCut] at h, fun _ => ⟨[], fun i e h => by simp [fstCut] at h⟩⟩,
      fun _ i i' a b h => by simp [fstCut] at h, fun _ i i' a b h => by simp [fstCut] at h,
      fun i a b h => by simp at h,
      ⟨fun _ => 0, fun _ => 0, fun _ _ _ _ _ _ _ => ⟨rfl, rfl⟩, fun i a b h => by simp at h⟩,
      ⟨fun i a b h => by simp at h, fun i i' a b h => by simp at h, fun i i' a b h => by simp at h⟩,
      sliceSound_none K R N j cR₀ xL.1.1 y.2,
      fun _ _ => ⟨fun i i' a b h => by simp [fstCut] at h, fun _ _ => rfl⟩, fun _ _ _ _ _ _ => rfl⟩
  · intro x y m state' sent h' hle' _
    obtain ⟨m, δ, hδ, shiftD⟩ := m
    exact sliceReshare_after K real R s pre net₀ j xL xR inv x y m δ hδ shiftD state' sent h' hle'

end ThresholdLeanXmss.Mpc
