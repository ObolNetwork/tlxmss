module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.StepReshareErr

/-!
# Error of a reshare round

The carrier of each term accounts for its contribution to the shift. When all honest operators
survive the round, the reshare preserves the difference between the honest products.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal Finset

attribute [local instance] Classical.propDecidable

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E : Type} {P : Type} [Field E] [Algebra Bit E] (K : Constants C E)
  (R : Run C P) (real : Hash C (OracleComp (unifSpec + hs)))

/-- **Carrier of a term.** The operator that fills the term carries it. Its owner carries it if no
operator fills it. -/
def carrier (T : C.Term) : C.Party := (filler K .peer T 0).getD (K.owner T)

/-- The operator that fills a term carries it. -/
theorem carrier_filled (f : C.Party) : carrier K (K.filled f) = f := by
  have hs : (C.parties.find? (K.filled · = K.filled f)).isSome := by
    rw [List.find?_isSome]
    exact ⟨f, by simp [Committee.parties], by simp⟩
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hs
  have e := K.filled.injective (by simpa using List.find?_some hj)
  simp only [carrier, filler, hj, Option.getD_some, e]

/-- The owner carries an unfilled term. -/
theorem carrier_unfilled (T : C.Term) (hT : T ∉ filledTerms K) : carrier K T = K.owner T := by
  have none : filler K .peer T 0 = none := by
    simp only [filler, List.find?_eq_none]
    intro f _ h
    exact hT (Finset.mem_map.2 ⟨f, Finset.mem_univ _, by simpa using h⟩)
  simp [carrier, none]

/-- The carrier of a term holds it. -/
theorem carrier_held (T : C.Term) : carrier K T ∈ C.holders T := by
  by_cases hT : T ∈ filledTerms K
  · obtain ⟨f, _, rfl⟩ := Finset.mem_map.1 hT
    rw [carrier_filled]
    exact K.filled_held f
  · rw [carrier_unfilled K T hT]
    exact K.owner_held T

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The new share of the term that an operator fills is its own value `u`. -/
private theorem reshareZ_own (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C))) (ctx : Context C)
    (v : ℕ → E) (count : ℕ) (rz : PrssOutput C E) (inbox : Mail C E) (g : ℕ) (hg : g < count) :
    reshareZ hash K ctx v count rz inbox (K.filled ctx.self) g = reshareU K ctx v rz g := by
  have single : Finset.univ.filter (fun k : C.Party => K.filled k = K.filled ctx.self) =
      {ctx.self} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hk => K.filled.injective hk, fun hk => hk ▸ rfl⟩
  have hf : K.filled ctx.self ∈ filledTerms K := Finset.mem_map_of_mem _ (Finset.mem_univ _)
  have hi : ¬ (ctx.self ∉ C.holders (K.filled ctx.self) ∨ count ≤ g) := by
    simp [K.filled_held, hg]
  unfold reshareZ
  rw [ite_eq_right hi, ite_eq_left hf, single, Finset.sum_singleton, ite_eq_left rfl]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The new share of an unfilled term is the draw of the term. -/
private theorem reshareZ_unfilled (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C)))
    (ctx : Context C) (v : ℕ → E) (count : ℕ) (rz : PrssOutput C E) (inbox : Mail C E) (T : C.Term)
    (hT : T ∉ filledTerms K) (held : ctx.self ∈ C.holders T) (g : ℕ) (hg : g < count) :
    reshareZ hash K ctx v count rz inbox T g = rz.1 T g := by
  have hi : ¬ (ctx.self ∉ C.holders T ∨ count ≤ g) := by simp [held, hg]
  unfold reshareZ
  rw [ite_eq_right hi, ite_eq_right hT]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- **The error of a reshare round.** When each honest operator is live after the round, the honest
`Conv` shares of the new sharings differ in the two runs by the difference of the sums of the honest
products. The draws keep `ReshareMid` and differ by a shift `δ` that is zero at the known keys. -/
private theorem reshareRound_err [CharP E 2] {ρ₀ α : Type} (stL stR : C.Party → Option ρ₀)
    (ctx : ρ₀ → Context C) (lbl : ρ₀ → ℕ) (val : ρ₀ → ℕ → E) (count ρ : ℕ)
    (g : ρ₀ → PrssOutput C E → Mail C E → Option α) (cL cR : World hs C)
    (selfL : ∀ i a, stL i = some a → (ctx a).self = i)
    (selfR : ∀ i b, stR i = some b → (ctx b).self = i)
    (live : ∀ i, (stL i).isSome = (stR i).isSome)
    (x y : (C.Party → Option (PrssOutput C E)) × World hs C)
    (mid : ReshareMid K R stL stR ctx val count ρ cL cR x y)
    (δ : KeyName C → ℕ → E) (hδ : ∀ n, ¬ Hidden R.D n → δ n = fun _ => 0)
    (shift : ∀ i rL rR, i ∉ R.D.1 → x.1 i = some rL → y.1 i = some rR →
      (∀ T, ∀ k < count, rL.1 T k = rR.1 T k + if i ∈ C.holders T then δ (.term T) k else 0) ∧
      ∀ j (h : i ≠ j), ∀ k < count, rL.2 j k = rR.2 j k + δ (.pair (C.pairOf i j h)) k)
    (sent : C.Party → C.Party → Option (Msg E))
    (allL : ∀ i, i ∉ R.D.1 → (roundState R.D (reshareLoc K R real ctx lbl count)
      (reshareMsg K R real ctx val count) g stL x.1 sent i).isSome)
    (allR : ∀ i, i ∉ R.D.1 → (roundState R.D (reshareLoc K R real ctx lbl count)
      (reshareMsg K R real ctx val count) g stR y.1 sent i).isSome)
    (aL bR : C.Party → ρ₀) (rLf rRf : C.Party → PrssOutput C E)
    (haL : ∀ i, i ∉ R.D.1 → stL i = some (aL i)) (hbR : ∀ i, i ∉ R.D.1 → stR i = some (bR i))
    (hrL : ∀ i, i ∉ R.D.1 → x.1 i = some (rLf i)) (hrR : ∀ i, i ∉ R.D.1 → y.1 i = some (rRf i))
    (k : ℕ) (hk : k < count) :
    interpolate K R.D.1 (fun i => conv K (ctx (aL i))
        (reshareZ (hiddenHash real R.D) K (ctx (aL i)) (val (aL i)) count (rLf i)
          (reshareInbox K R real ctx lbl val count g stL x.1 sent i)) k) 0 -
      interpolate K R.D.1 (fun i => conv K (ctx (bR i))
        (reshareZ (hiddenHash real R.D) K (ctx (bR i)) (val (bR i)) count (rRf i)
          (reshareInbox K R real ctx lbl val count g stR y.1 sent i)) k) 0 =
      ∑ i ∈ univ.filter (· ∉ R.D.1), (val (aL i) k - val (bR i) k) := by
  set H := hiddenHash real R.D
  set WL := fun i => reshareZ H K (ctx (aL i)) (val (aL i)) count (rLf i)
    (reshareInbox K R real ctx lbl val count g stL x.1 sent i) with hWL
  set WR := fun i => reshareZ H K (ctx (bR i)) (val (bR i)) count (rRf i)
    (reshareInbox K R real ctx lbl val count g stR y.1 sent i) with hWR
  let ctxL : C.Party → Context C := fun i => if i ∈ R.D.1 then localContext i else ctx (aL i)
  let ctxR : C.Party → Context C := fun i => if i ∈ R.D.1 then localContext i else ctx (bR i)
  have cL' : ∀ i, i ∉ R.D.1 → ctxL i = ctx (aL i) := fun i hi => by simp [ctxL, hi]
  have cR' : ∀ i, i ∉ R.D.1 → ctxR i = ctx (bR i) := fun i hi => by simp [ctxR, hi]
  have sL : ∀ i, (ctxL i).self = i := fun i => by
    by_cases hi : i ∈ R.D.1
    · simp [ctxL, hi, localContext]
    · rw [cL' i hi]; exact selfL i _ (haL i hi)
  have sR : ∀ i, (ctxR i).self = i := fun i => by
    by_cases hi : i ∈ R.D.1
    · simp [ctxR, hi, localContext]
    · rw [cR' i hi]; exact selfR i _ (hbR i hi)
  -- The live entries after the round have no abort frame in their inbox.
  have abortL : ∀ i, i ∉ R.D.1 → ∀ j,
      Msg.isAbort (reshareInbox K R real ctx lbl val count g stL x.1 sent i j) = false :=
    fun i hi => by
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (allL i hi)
      exact (reshareState_some K R real ctx lbl val count g stL x.1 sent i z hz).choose_spec.choose_spec.2.2.2.1
  have abortR : ∀ i, i ∉ R.D.1 → ∀ j,
      Msg.isAbort (reshareInbox K R real ctx lbl val count g stR y.1 sent i j) = false :=
    fun i hi => by
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (allR i hi)
      exact (reshareState_some K R real ctx lbl val count g stR y.1 sent i z hz).choose_spec.choose_spec.2.2.2.1
  have hrsL : ∀ j r, x.1 j = some r → ∃ a, stL j = some a := fun j r hr => by
    have hn : stL j ≠ none := fun e => by rw [((mid.1 j).1).2 (Or.inr e)] at hr; cases hr
    exact Option.ne_none_iff_exists'.1 hn
  have hrsR : ∀ j r, y.1 j = some r → ∃ b, stR j = some b := fun j r hr => by
    have hx : x.1 j ≠ none := fun e => by rw [((mid.1 j).2).2 e] at hr; cases hr
    obtain ⟨r', hr'⟩ := Option.ne_none_iff_exists'.1 hx
    obtain ⟨a, ha⟩ := hrsL j r' hr'
    have hl := live j
    rw [ha] at hl
    exact Option.isSome_iff_exists.1 hl.symm
  have honestCarrier : ∀ T, ¬ KnownTo R.D.1 T → carrier K T ∉ R.D.1 := fun T hT m =>
    hT ⟨_, m, carrier_held K T⟩
  have result := reshare_honestValue_sub K R ctxL ctxR sL sR (fun i => val (aL i))
    (fun i => val (bR i)) rLf rRf δ k (fun n hn => by rw [hδ n hn])
    (fun i hi T => (shift i (rLf i) (rRf i) hi (hrL i hi) (hrR i hi)).1 T k hk)
    (fun i hi j h => (shift i (rLf i) (rRf i) hi (hrL i hi) (hrR i hi)).2 j h k hk)
    WL WR
    (fun i T hi hT _ => reshareZ_known K R real stL stR ctx lbl val count ρ g cL cR selfL selfR
      live x y mid sent i (aL i) (bR i) (rLf i) (rRf i) (haL i hi) (hbR i hi) (hrL i hi) (hrR i hi)
      T hT k hk)
    (fun T g => WL (carrier K T) T g) (fun T g => WR (carrier K T) T g)
    (fun i T hi hT hold => ⟨reshareZ_lacked K R real stL ctx lbl val count g selfL x.1 hrsL
        mid.2.2.1 sent i (carrier K T) (aL i) (aL (carrier K T)) (rLf i) (rLf (carrier K T))
        (haL i hi) (haL _ (honestCarrier T hT)) (hrL i hi) (hrL _ (honestCarrier T hT)) hi
        (honestCarrier T hT) (abortL i hi) (abortL _ (honestCarrier T hT)) T hT hold
        (carrier_held K T) k hk,
      reshareZ_lacked K R real stR ctx lbl val count g selfR y.1 hrsR
        mid.2.2.2.1 sent i (carrier K T) (bR i) (bR (carrier K T)) (rRf i) (rRf (carrier K T))
        (hbR i hi) (hbR _ (honestCarrier T hT)) (hrR i hi) (hrR _ (honestCarrier T hT)) hi
        (honestCarrier T hT) (abortR i hi) (abortR _ (honestCarrier T hT)) T hT hold
        (carrier_held K T) k hk⟩)
    (fun i hl => by
      have hi : i ∉ R.D.1 := fun m => hl ⟨i, m, K.filled_held i⟩
      have sa := selfL i _ (haL i hi)
      have sb := selfR i _ (hbR i hi)
      simp only [carrier_filled, hWL, hWR, cL' i hi, cR' i hi]
      have oa := reshareZ_own K H (ctx (aL i)) (val (aL i)) count (rLf i)
        (reshareInbox K R real ctx lbl val count g stL x.1 sent i) k hk
      have ob := reshareZ_own K H (ctx (bR i)) (val (bR i)) count (rRf i)
        (reshareInbox K R real ctx lbl val count g stR y.1 sent i) k hk
      rw [sa] at oa
      rw [sb] at ob
      exact ⟨oa, ob⟩)
    (fun T hf hT => by
      have ho : K.owner T ∉ R.D.1 := fun m => hT ⟨_, m, K.owner_held T⟩
      have sa := selfL _ _ (haL _ ho)
      have sb := selfR _ _ (hbR _ ho)
      simp only [carrier_unfilled K T hf, hWL, hWR]
      rw [reshareZ_unfilled K H _ _ count _ _ T hf (by rw [sa]; exact K.owner_held T) k hk,
        reshareZ_unfilled K H _ _ count _ _ T hf (by rw [sb]; exact K.owner_held T) k hk,
        (shift _ _ _ ho (hrL _ ho) (hrR _ ho)).1 T k hk, ite_eq_left (K.owner_held T)])
    (fun i hi hK => by
      rw [cL' i hi, cR' i hi]
      exact (mid.2.1 i (aL i) (bR i) (rLf i) (rRf i) (haL i hi) (hbR i hi) (hrL i hi)
        (hrR i hi)).1 hK k hk)
  have eL := interpolate_congr_honest K R.D.1 (fun i => conv K (ctxL i) (WL i) k)
    (fun i => conv K (ctx (aL i)) (WL i) k) (fun i hi => by simp only [cL' i hi]) 0
  have eR := interpolate_congr_honest K R.D.1 (fun i => conv K (ctxR i) (WR i) k)
    (fun i => conv K (ctx (bR i)) (WR i) k) (fun i hi => by simp only [cR' i hi]) 0
  rw [eL, eR] at result
  exact result

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- **`ReshareErrEq` of a reshare round.** The outputs of a reshare round keep `ReshareErrEq`
with the sums of the honest products before the round, when the draws keep `ReshareMid` and differ
by a shift that is zero at the known keys, and each new entry holds the new sharing `reshareZ`. -/
theorem reshareErrEq_of_round [CharP E 2] {ρ₀ α σ : Type} (stL stR : C.Party → Option ρ₀)
    (ctx : ρ₀ → Context C) (lbl : ρ₀ → ℕ) (val : ρ₀ → ℕ → E) (ρ : ℕ)
    (g : ρ₀ → PrssOutput C E → Mail C E → Option α) (cL cR : World hs C)
    (selfL : ∀ i a, stL i = some a → (ctx a).self = i)
    (selfR : ∀ i b, stR i = some b → (ctx b).self = i)
    (live : ∀ i, (stL i).isSome = (stR i).isSome)
    (x y : (C.Party → Option (PrssOutput C E)) × World hs C)
    (mid : ReshareMid K R stL stR ctx val 2 ρ cL cR x y)
    (δ : KeyName C → ℕ → E) (hδ : ∀ n, ¬ Hidden R.D n → δ n = fun _ => 0)
    (shift : ∀ i rL rR, i ∉ R.D.1 → x.1 i = some rL → y.1 i = some rR →
      (∀ T, ∀ k < 2, rL.1 T k = rR.1 T k + if i ∈ C.holders T then δ (.term T) k else 0) ∧
      ∀ j (h : i ≠ j), ∀ k < 2, rL.2 j k = rR.2 j k + δ (.pair (C.pairOf i j h)) k)
    (sent : C.Party → C.Party → Option (Msg E))
    (ctx' : α → Context C) (out : α → Shares C E)
    (hg : ∀ e r inbox z, g e r inbox = some z →
      ctx' z = ctx e ∧ out z = reshareZ (hiddenHash real R.D) K (ctx e) (val e) 2 r inbox)
    (liveRound : ∀ i, (roundState R.D (reshareLoc K R real ctx lbl 2)
      (reshareMsg K R real ctx val 2) g stL x.1 sent i).isSome =
        (roundState R.D (reshareLoc K R real ctx lbl 2)
          (reshareMsg K R real ctx val 2) g stR y.1 sent i).isSome)
    (cL₀ : Cut C P (World hs C) σ) :
    ReshareErrEq K R ctx' out
      (fun k => ∑ i ∈ univ.filter (· ∉ R.D.1), ((stL i).map (val · k)).getD 0)
      (fun k => ∑ i ∈ univ.filter (· ∉ R.D.1), ((stR i).map (val · k)).getD 0) cL₀
      (roundState R.D (reshareLoc K R real ctx lbl 2) (reshareMsg K R real ctx val 2) g stL x.1 sent)
      (roundState R.D (reshareLoc K R real ctx lbl 2) (reshareMsg K R real ctx val 2) g stR y.1
        sent) := by
  intro allL _ k hk
  have allR : ∀ i, i ∉ R.D.1 → (roundState R.D (reshareLoc K R real ctx lbl 2)
      (reshareMsg K R real ctx val 2) g stR y.1 sent i).isSome := fun i hi => by
    rw [← liveRound i]; exact allL i hi
  unfold honestValue
  by_cases hne : ∃ i, i ∉ R.D.1
  · obtain ⟨i₀, hi₀⟩ := hne
    obtain ⟨zL₀, hzL₀⟩ := Option.isSome_iff_exists.1 (allL i₀ hi₀)
    obtain ⟨eL₀, rL₀, -⟩ := reshareState_some K R real ctx lbl val 2 g stL x.1 sent i₀ zL₀ hzL₀
    obtain ⟨zR₀, hzR₀⟩ := Option.isSome_iff_exists.1 (allR i₀ hi₀)
    obtain ⟨eR₀, rR₀, -⟩ := reshareState_some K R real ctx lbl val 2 g stR y.1 sent i₀ zR₀ hzR₀
    have exL : ∀ i, ∃ (a : ρ₀) (r : PrssOutput C E) (z : α), i ∉ R.D.1 →
        roundState R.D (reshareLoc K R real ctx lbl 2) (reshareMsg K R real ctx val 2) g stL x.1
          sent i = some z ∧ stL i = some a ∧ x.1 i = some r ∧
        g a r (reshareInbox K R real ctx lbl val 2 g stL x.1 sent i) = some z := fun i => by
      by_cases hi : i ∈ R.D.1
      · exact ⟨eL₀, rL₀, zL₀, fun h => absurd hi h⟩
      · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (allL i hi)
        obtain ⟨a, r, ha, hr, -, -, hgz⟩ := reshareState_some K R real ctx lbl val 2 g stL x.1 sent
          i z hz
        exact ⟨a, r, z, fun _ => ⟨hz, ha, hr, hgz⟩⟩
    have exR : ∀ i, ∃ (b : ρ₀) (r : PrssOutput C E) (z : α), i ∉ R.D.1 →
        roundState R.D (reshareLoc K R real ctx lbl 2) (reshareMsg K R real ctx val 2) g stR y.1
          sent i = some z ∧ stR i = some b ∧ y.1 i = some r ∧
        g b r (reshareInbox K R real ctx lbl val 2 g stR y.1 sent i) = some z := fun i => by
      by_cases hi : i ∈ R.D.1
      · exact ⟨eR₀, rR₀, zR₀, fun h => absurd hi h⟩
      · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (allR i hi)
        obtain ⟨b, r, hb, hr, -, -, hgz⟩ := reshareState_some K R real ctx lbl val 2 g stR y.1 sent
          i z hz
        exact ⟨b, r, z, fun _ => ⟨hz, hb, hr, hgz⟩⟩
    choose aL rLf zL hL using exL
    choose bR rRf zR hR using exR
    have err := reshareRound_err K R real stL stR ctx lbl val 2 ρ g cL cR selfL selfR live x y mid
      δ hδ shift sent allL allR aL bR rLf rRf (fun i hi => (hL i hi).2.1)
      (fun i hi => (hR i hi).2.1) (fun i hi => (hL i hi).2.2.1) (fun i hi => (hR i hi).2.2.1) k hk
    have eA := interpolate_congr_honest K R.D.1 (fun i => ((roundState R.D
      (reshareLoc K R real ctx lbl 2) (reshareMsg K R real ctx val 2) g stL x.1 sent i).map
        fun a => conv K (ctx' a) (out a) k).getD 0)
      (fun i => conv K (ctx (aL i)) (reshareZ (hiddenHash real R.D) K (ctx (aL i)) (val (aL i)) 2
        (rLf i) (reshareInbox K R real ctx lbl val 2 g stL x.1 sent i)) k)
      (fun i hi => by
        obtain ⟨c, o⟩ := hg _ _ _ _ (hL i hi).2.2.2
        rw [(hL i hi).1]
        simp only [Option.map_some, Option.getD_some, c, o]) 0
    have eB := interpolate_congr_honest K R.D.1 (fun i => ((roundState R.D
      (reshareLoc K R real ctx lbl 2) (reshareMsg K R real ctx val 2) g stR y.1 sent i).map
        fun a => conv K (ctx' a) (out a) k).getD 0)
      (fun i => conv K (ctx (bR i)) (reshareZ (hiddenHash real R.D) K (ctx (bR i)) (val (bR i)) 2
        (rRf i) (reshareInbox K R real ctx lbl val 2 g stR y.1 sent i)) k)
      (fun i hi => by
        obtain ⟨c, o⟩ := hg _ _ _ _ (hR i hi).2.2.2
        rw [(hR i hi).1]
        simp only [Option.map_some, Option.getD_some, c, o]) 0
    have pL : ∑ i ∈ univ.filter (· ∉ R.D.1), ((stL i).map (val · k)).getD 0 =
        ∑ i ∈ univ.filter (· ∉ R.D.1), val (aL i) k :=
      Finset.sum_congr rfl fun i hi => by
        rw [(hL i (Finset.mem_filter.1 hi).2).2.1]; rfl
    have pR : ∑ i ∈ univ.filter (· ∉ R.D.1), ((stR i).map (val · k)).getD 0 =
        ∑ i ∈ univ.filter (· ∉ R.D.1), val (bR i) k :=
      Finset.sum_congr rfl fun i hi => by
        rw [(hR i (Finset.mem_filter.1 hi).2).2.1]; rfl
    rw [Finset.sum_sub_distrib] at err
    dsimp only
    rw [eA, eB, pL, pR]
    linear_combination err
  · simp only [not_exists, not_not] at hne
    have empty : univ.filter (· ∉ R.D.1) = (∅ : Finset C.Party) :=
      Finset.filter_eq_empty_iff.2 fun i _ h => h (hne i)
    dsimp only
    rw [empty, Finset.sum_empty, Finset.sum_empty,
      interpolate_congr_honest K R.D.1 _ (fun _ => 0) (fun i hi => absurd (hne i) hi),
      interpolate_congr_honest K R.D.1 (fun i => ((roundState R.D
        (reshareLoc K R real ctx lbl 2) (reshareMsg K R real ctx val 2) g stR y.1 sent i).map
          fun a => conv K (ctx' a) (out a) k).getD 0) (fun _ => 0)
        (fun i hi => absurd (hne i) hi)]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The value of the honest `Conv` shares of vectors with one value `X` at the honest holders of each
term is the secret of `X`. -/
theorem honestValue_conv_eq {ρ₀ : Type} (st : C.Party → Option ρ₀) (ctx : ρ₀ → Context C)
    (self : ∀ i a, st i = some a → (ctx a).self = i) (all : ∀ i, i ∉ R.D.1 → (st i).isSome)
    (v : ρ₀ → Shares C E) (X : Shares C E)
    (hx : ∀ i a, i ∉ R.D.1 → st i = some a → ∀ T, i ∈ C.holders T → v a T = X T) (k : ℕ) :
    honestValue K R (fun i => (st i).map fun a => conv K (ctx a) (v a) k) = ∑ T, X T k := by
  unfold honestValue
  rw [interpolate_congr_honest K R.D.1 _
    (fun i => conv K (localContext i) (((st i).map v).getD X) k) (fun i hi => by
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (all i hi)
      simp only [ha, Option.map_some, Option.getD_some]
      rw [conv_eq_of_self K (ctx a) (localContext i) (by rw [self i a ha]; rfl)])]
  exact sound_interpolate_conv K R.D _ X (fun i hi T hT => by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (all i hi)
    simp only [ha, Option.map_some, Option.getD_some]
    exact hx i a hi ha T hT) k

omit [Algebra Bit E] in
/-- For each vector, honest holders agree within a run and shares of known terms match across
runs. These are the vector hypotheses of `sliceReshareErrEq_of_round`. -/
theorem vec_of_agree {ρ₀ : Type} (stL stR : C.Party → Option ρ₀) (u v : ρ₀ → Shares C E)
    (allL : ∀ i, i ∉ R.D.1 → (stL i).isSome) (live : ∀ i, (stL i).isSome = (stR i).isSome)
    (agreeL : ∀ i i' a b, stL i = some a → stL i' = some b → ∀ T, i ∉ R.D.1 → i' ∉ R.D.1 →
      i ∈ C.holders T → i' ∈ C.holders T → u a T = u b T ∧ v a T = v b T)
    (agreeR : ∀ i i' a b, stR i = some a → stR i' = some b → ∀ T, i ∉ R.D.1 → i' ∉ R.D.1 →
      i ∈ C.holders T → i' ∈ C.holders T → u a T = u b T ∧ v a T = v b T)
    (known : ∀ i a b, stL i = some a → stR i = some b → ∀ T, KnownTo R.D.1 T →
      u a T = u b T ∧ v a T = v b T) :
    ∃ X Y X' Y' : Shares C E,
      (∀ i e, i ∉ R.D.1 → stL i = some e → ∀ T, i ∈ C.holders T → u e T = X T ∧ v e T = Y T) ∧
      (∀ i e, i ∉ R.D.1 → stR i = some e → ∀ T, i ∈ C.holders T → u e T = X' T ∧ v e T = Y' T) ∧
      ∀ T, KnownTo R.D.1 T → X T = X' T ∧ Y T = Y' T := by
  have allR : ∀ i, i ∉ R.D.1 → (stR i).isSome := fun i hi => by rw [← live i]; exact allL i hi
  let pick : (C.Party → Option ρ₀) → (ρ₀ → Shares C E) → Shares C E := fun st w T =>
    if h : ∃ l, l ∉ R.D.1 ∧ l ∈ C.holders T then ((st h.choose).map w).getD 0 T else 0
  have pickAt : ∀ (st : C.Party → Option ρ₀) (w : ρ₀ → Shares C E) T
      (h : ∃ l, l ∉ R.D.1 ∧ l ∈ C.holders T) (a : ρ₀), st h.choose = some a →
      pick st w T = w a T := fun st w T h a ha => by
    simp only [pick, dite_eq_left_of_eq_true (eq_true h), ha, Option.map_some, Option.getD_some]
  refine ⟨pick stL u, pick stL v, pick stR u, pick stR v, fun i e hi he T hT => ?_,
    fun i e hi he T hT => ?_, fun T hK => ?_⟩
  · have h : ∃ l, l ∉ R.D.1 ∧ l ∈ C.holders T := ⟨i, hi, hT⟩
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (allL _ h.choose_spec.1)
    rw [pickAt stL u T h a ha, pickAt stL v T h a ha]
    exact agreeL i _ e a he ha T hi h.choose_spec.1 hT h.choose_spec.2
  · have h : ∃ l, l ∉ R.D.1 ∧ l ∈ C.holders T := ⟨i, hi, hT⟩
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (allR _ h.choose_spec.1)
    rw [pickAt stR u T h a ha, pickAt stR v T h a ha]
    exact agreeR i _ e a he ha T hi h.choose_spec.1 hT h.choose_spec.2
  · by_cases h : ∃ l, l ∉ R.D.1 ∧ l ∈ C.holders T
    · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (allL _ h.choose_spec.1)
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (allR _ h.choose_spec.1)
      rw [pickAt stL u T h a ha, pickAt stL v T h a ha, pickAt stR u T h b hb,
        pickAt stR v T h b hb]
      exact known _ a b ha hb T hK
    · simp only [pick, dite_eq_right_of_eq_false (eq_false h), and_self]

end ThresholdLeanXmss.Mpc
