module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerGhost

/-!
# Proofs: the steps of the potentials on the ghost run

An own call moves the projected state as the own call of the model, so the steps of the model hold.
A request with no new binding keeps the projected state. A new binding appends its entry to the
guarded ledger. It writes a base and keeps every encoding lookup at another leaf index. If its guard
holds, its probability to select an input that the cache before the search partners is at most
`Φ / 2^128`. If its guard fails, the projected entry has no signature.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace LeanXmssStaged.CappedChain

open XmssSecurity (Ghost.Inv Ghost.State HashSpec OracleWorld Randomness SigningCacheEntry
    SigningCacheEntry.signature SigningCacheTrace
    SigningCacheTrace.PreservesOtherValidEncodingInputs
    SigningCacheTrace.SuccessfulEncodingsCached SigningSpec digestBits
    encodingInputLeafIndex?_encodingInput signingCacheTraceUpdate)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability hiding SigningSpec
open XmssSecurity.Ghost XmssSecurity.Partner

local notation "N" => ((2 ^ digestBits : ℕ) : ℝ≥0∞)

/-! ## The selection of a new binding -/

/-- The selected randomizer of the entry of a request. -/
def selected (bs : SigningCacheTrace) : Option Randomness :=
  (bs.head?.bind SigningCacheEntry.signature).map (·.randomness)

/-- The selected randomizer of a new binding has the law of the binding of the model, as an
upper bound for each value. -/
theorem request_selected_le {v : View} {st : StateE} {q : RequestA} {e : Xmss.LeafIndex}
    {m : Xmss.Message} {c : QueryCache HashSpec} (hnew : newBinding st q = some (e, m))
    (hparameter : v.secretKey.parameter = toDigest st.key.publicParam)
    (hfresh : FreshBase c st.key e m) (ρ : Randomness)
    (hhit : IsHit c v.secretKey.parameter (toLeafIndex e) (toMessage m, ρ)) :
    Pr{let x ← (ledgerRequest v st q).run c}[selected x.1.2 = some ρ] ≤
      W c v.secretKey.parameter (toLeafIndex e) (toMessage m, ρ) * N⁻¹ := by
  set bw := (simulateQ HashSpec.romImpl
    (liftM (st.bindWith (search Xmss.Unforgeability.H) e m) : OracleComp OracleWorld StateE)).run c
  set entry := fun y : StateE × QueryCache HashSpec => searchedEntry v e m (y.1.found e) c y.2
  have hmarginal : Pr{let x ← (ledgerRequest v st q).run c}[selected x.1.2 = some ρ] ≤
      Pr{let y ← bw}[selected [entry y] = some ρ] := by
    unfold ledgerRequest
    rw [hnew]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    classical
    rw [prEvent_bind_eq_tsum, prEvent_eq_tsum_ite]
    refine tsum_le_tsum fun y => ?_
    split_ifs with hy
    · exact mul_le_of_le_one_right' (prEvent_le_one _)
    · refine le_of_eq (mul_eq_zero_of_right _ ?_)
      refine prEvent_eq_zero_of_forall_mem_support _ _ fun x hx hsel => hy ?_
      simp only [StateT.run_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx
      obtain ⟨w, -, rfl⟩ := hx
      exact hsel
  have hlaw := bindingSelectionLaw_of_searchLaw searchLawAtFreshBase v st q e m c hnew
    hparameter hfresh
  have h := hlaw.prEvent_eq (· = some ρ)
  rw [prEvent_map, prEvent_map, prEvent_map] at h
  refine hmarginal.trans (le_of_eq ?_ |>.trans
    (bindLeaf_select_le v.secretKey (toLeafIndex e) (toMessage m) c ρ hhit))
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · refine prEvent_congr_of_support _ _ _ fun z _ => ?_
    cases z.1.result <;> simp

/-- A guarded new binding selects a partnered input with probability at most `Φ / 2^128`. -/
theorem request_collision_le {v : View} {pk : PublicKeyA} {initial st : StateE}
    {c : QueryCache HashSpec} {l : SLog} (hs : SourceAt v pk initial st c l) {q : RequestA}
    {e : Xmss.LeafIndex} {m : Xmss.Message} (hnew : newBinding st q = some (e, m))
    (hfresh : FreshBase c st.key e m) :
    Pr{let x ← (ledgerRequest v st q).run c}[∃ E ∈ x.1.2,
        E.CachedSelectionCollision v.secretKey c] ≤
      Φ c v.secretKey.parameter (toLeafIndex e) * N⁻¹ := by
  classical
  set P := v.secretKey.parameter
  set S : Finset Randomness :=
    Finset.univ.filter fun ρ => IsPartnered c P (toLeafIndex e) (toMessage m, ρ)
  have hempty : LedgerFacts v.secretKey [] :=
    ⟨by simp, by simp [SigningCacheTrace.SuccessfulEncodingsCached], by simp,
      by simp [SigningCacheTrace.PreservesOtherValidEncodingInputs]⟩
  calc _ ≤ Pr{let x ← (ledgerRequest v st q).run c}[∃ ρ ∈ S, selected x.1.2 = some ρ] := by
        refine prEvent_mono_of_support _ _ _ fun x hx hev => ?_
        obtain ⟨E, hE, sig, so, zz, oo, hsig, hso, hoo, hz, htr⟩ := hev
        have hf := LedgerFacts.request hs hempty q x hx
        obtain ⟨-, hcases⟩ := mem_support_ledgerRequest hx
        rcases hcases with ⟨hnone, -⟩ | ⟨e', m', found, post, hnew', -, -, hentry, -⟩
        · rw [hnew] at hnone; cases hnone
        rw [hnew] at hnew'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hnew')
        rw [hentry, List.mem_singleton] at hE
        subst hE
        have hmem : searchedEntry v e m found c post ∈ ([] ++ x.1.2 : SigningCacheTrace) := by
          simp [hentry]
        have hvalid := hf.valid _ hmem sig so hsig (hf.mono _ hmem hso)
        refine ⟨sig.randomness, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · exact ⟨so, hso, hvalid, zz, hz, oo, hoo, htr.symm⟩
        · simp [selected, hentry, hsig]
    _ ≤ ∑ ρ ∈ S, Pr{let x ← (ledgerRequest v st q).run c}[selected x.1.2 = some ρ] :=
        prEvent_exists_finset_le S _ _
    _ ≤ ∑ ρ ∈ S, W c P (toLeafIndex e) (toMessage m, ρ) * N⁻¹ := by
        refine Finset.sum_le_sum fun ρ hρ => request_selected_le hnew hs.param.symm hfresh ρ ?_
        obtain ⟨o, ho, hv, -⟩ := (Finset.mem_filter.mp hρ).2
        exact ⟨o, ho, hv⟩
    _ ≤ _ := by
        rw [← Finset.sum_mul]
        refine mul_le_mul' ?_ le_rfl
        rw [Φ, Fintype.sum_prod_type, Finset.sum_filter]
        exact Finset.single_le_sum (f := fun m' => ∑ ρ : Randomness,
          if IsPartnered c P (toLeafIndex e) (m', ρ) then W c P (toLeafIndex e) (m', ρ) else 0)
          (fun _ _ => zero_le) (Finset.mem_univ (toMessage m))

/-! ## The projected state after a step -/

/-- The entry of a binding, with its signature removed when the trace before it has a guess. -/
noncomputable def guardEntry (key : IdealKey) (pk : PublicKeyA) (trace : List Event)
    (E : SigningCacheEntry) : SigningCacheEntry := by
  classical
  exact if SeedGuess key pk trace then { E with signature := none } else E

theorem guardEntry_request (key : IdealKey) (pk : PublicKeyA) (trace : List Event)
    (E : SigningCacheEntry) :
    (guardEntry key pk trace E).request = E.request ∧
      (guardEntry key pk trace E).initialCache = E.initialCache ∧
      (guardEntry key pk trace E).finalCache = E.finalCache := by
  unfold guardEntry
  split_ifs <;> exact ⟨rfl, rfl, rfl⟩

/-- An own call moves the projected state as an own call of the model. -/
theorem ghost_world_expect (z : Input × View) {s : GhostState} (hs : GhostInv z s)
    (w : OracleWorld.Domain) (F : Ghost.State → ℝ≥0∞) :
    ∑' r, Pr{let x ← (ghostImpl z.2 (.inl w)).run s}[x = r] * F (proj z r.2) =
      ∑' r, Pr{let x ← (impl z.2.publicKey z.2.secretKey (.inl w)).run (proj z s)}[x = r] *
        F r.2 := by
  rw [ghostImpl_world, OracleComp.tsum_prEvent_map_mul,
    show proj z s = ((s.1.2, guarded z.1.1.2.key z.1.1.1 s.2.1 s.1.1.2.2), s.2.2) from rfl,
    expect_world]
  refine tsum_congr fun x => ?_
  have htick : gtick (.inl w) s.2.2 = tick (.inl w) s.2.2 := by
    rcases w with n | u
    · rw [tick_world_unif]; rfl
    · rw [tick_world_hash]; rfl
  simp only [proj, guarded_append _ _ _ _ _ hs.entries, htick]

/-- A request of the ghost run is a request of the instrumented signer. -/
theorem ghost_request_expect (z : Input × View) (s : GhostState) (q : RequestA)
    (F : GhostState → ℝ≥0∞) :
    ∑' r, Pr{let x ← (ghostImpl z.2 (.inr q)).run s}[x = r] * F r.2 =
      ∑' x, Pr{let y ← (ledgerRequest z.2 s.1.1.1 q).run s.1.2}[y = x] *
        F (((x.1.1.2, s.1.1.2.1 ++ [⟨q, x.1.1.1⟩], s.1.1.2.2 ++ x.1.2), x.2),
          s.2.1 ++ [Event.request q x.1.1.1], s.2.2) := by
  rw [ghostImpl_request, OracleComp.tsum_prEvent_map_mul]

/-- A request with no new binding keeps the projected state. -/
theorem proj_request_none {j : StartLaw} (hj : Starts j) {z : Input × View} (hz : z ∈ support j)
    {s : GhostState} (hs : GhostInv z s) {q : RequestA} (hnew : newBinding s.1.1.1 q = none)
    (x : ((Option AnswerA × StateE) × SigningCacheTrace) × QueryCache HashSpec)
    (hx : x ∈ support ((ledgerRequest z.2 s.1.1.1 q).run s.1.2)) :
    proj z ((((x.1.1.2, s.1.1.2.1 ++ [⟨q, x.1.1.1⟩], s.1.1.2.2 ++ x.1.2), x.2),
      s.2.1 ++ [Event.request q x.1.1.1], s.2.2)) = proj z s := by
  obtain ⟨hrun, hcases⟩ := mem_support_ledgerRequest hx
  have hnil : x.1.2 = [] := by
    rcases hcases with ⟨-, hnil, -⟩ | ⟨e, m, -, -, hnew', -⟩
    · exact hnil
    · rw [hnew] at hnew'; cases hnew'
  have hc := request_cache_eq (hj.2.2 z hz).1 hs.1.1 hs.2.1 (hj.view hz) hnew _ hrun
  simp only [proj, hnil, List.append_nil, guarded_append _ _ _ _ _ hs.entries]
  rw [show x.2 = s.1.2 from hc]

/-- A new binding appends its guarded entry. Its request writes a base and keeps every encoding
lookup at another leaf index. If the guard fails, the entry has no signature. -/
theorem proj_request_new {j : StartLaw} (hj : Starts j) {z : Input × View} (hz : z ∈ support j)
    {s : GhostState} (hs : GhostInv z s) {q : RequestA} {e : Xmss.LeafIndex} {m : Xmss.Message}
    (hnew : newBinding s.1.1.1 q = some (e, m))
    (x : ((Option AnswerA × StateE) × SigningCacheTrace) × QueryCache HashSpec)
    (hx : x ∈ support ((ledgerRequest z.2 s.1.1.1 q).run s.1.2)) :
    ∃ E, x.1.2 = [E] ∧ E.initialCache = s.1.2 ∧ E.finalCache = x.2 ∧
      E.request.leafIndex = toLeafIndex e ∧
      (∀ ℓ, toLeafIndex e ≠ ℓ → ∀ y,
        x.2 (input z.2.secretKey.parameter ℓ y) = s.1.2 (input z.2.secretKey.parameter ℓ y)) ∧
      proj z ((((x.1.1.2, s.1.1.2.1 ++ [⟨q, x.1.1.1⟩], s.1.1.2.2 ++ x.1.2), x.2),
        s.2.1 ++ [Event.request q x.1.1.1], s.2.2)) =
        ((x.2, guarded z.1.1.2.key z.1.1.1 s.2.1 s.1.1.2.2 ++
          [guardEntry z.1.1.2.key z.1.1.1 s.2.1 E]), s.2.2) := by
  obtain ⟨next, hnext, hlist⟩ :=
    request_new_support (hj.2.2 z hz).1 hs.1.1 hs.2.1 (hj.view hz) hnew x hx
  obtain ⟨hnone, hq⟩ := newBinding_eq_some hnew
  refine ⟨_, hlist, rfl, rfl, rfl, fun ℓ hℓ y => ?_, ?_⟩
  · exact bindWith_otherLeaf _ s.1.1.1 e m hs.1.1.param s.1.2 (next, x.2) hnext _ ℓ
      (encodingInputLeafIndex?_encodingInput _ ℓ y) (Ne.symm hℓ)
  · have htrace : ∀ event ∈ s.2.1, bindsLeaf e event = false := fun event hmem => by
      by_contra hb
      have := (hs.2.2.2.2 e).2 ⟨event, hmem, by simpa using hb⟩
      simp [hnone] at this
    have hevent : bindsLeaf e (Event.request q x.1.1.1) = true := by
      rcases hq with rfl | rfl <;> simp [bindsLeaf]
    simp only [proj, hlist, guarded, List.map_append, List.map_cons, List.map_nil]
    rw [← guarded, guarded_append _ _ _ _ _ hs.entries]
    have hg : guardOK z.1.1.2.key z.1.1.1 (s.2.1 ++ [Event.request q x.1.1.1])
        (searchedEntry z.2 e m (next.found e) s.1.2 x.2) ↔
          ¬ SeedGuess z.1.1.2.key z.1.1.1 s.2.1 := by
      unfold guardOK
      simp only [searchedEntry, ofLeafIndex_toLeafIndex, beforeBinding_new htrace hevent]
    unfold guardEntry
    by_cases hguess : SeedGuess z.1.1.2.key z.1.1.1 s.2.1
    · rw [ite_eq_right (fun h => hg.1 h hguess), ite_eq_left hguess]
      rfl
    · rw [ite_eq_left (hg.2 hguess), ite_eq_right hguess]
      rfl

/-- An own call of the ghost run is an own call of the model in the support. -/
theorem ghost_world_support (z : Input × View) {s : GhostState} (hs : GhostInv z s)
    {w : OracleWorld.Domain} {r : OracleWorld.Range w × GhostState}
    (hr : r ∈ support ((ghostImpl z.2 (.inl w)).run s)) :
    (r.1, proj z r.2) ∈ support ((impl z.2.publicKey z.2.secretKey (.inl w)).run (proj z s)) := by
  rw [ghostImpl_world, support_map] at hr
  obtain ⟨x, hx, rfl⟩ := hr
  rw [show proj z s = ((s.1.2, guarded z.1.1.2.key z.1.1.1 s.2.1 s.1.1.2.2), s.2.2) from rfl,
    impl_run, support_map, simulateQ_source_world]
  refine ⟨x, hx, ?_⟩
  have htick : gtick (.inl w) s.2.2 = tick (.inl w) s.2.2 := by
    rcases w with n | u
    · rw [tick_world_unif]; rfl
    · rw [tick_world_hash]; rfl
  simp [proj, guarded_append _ _ _ _ _ hs.entries, htick, signingCacheTraceUpdate]

/-! ## The steps of the potentials -/

/-- A cost of the model, charged on the own calls of the ghost run. -/
noncomputable def liftCost (z : Input × View)
    (cost : (OracleWorld + SigningSpec).Domain → Ghost.State → ℝ≥0∞) :
    AdversarySpec.Domain → GhostState → ℝ≥0∞
  | .inl w, s => cost (.inl w) (proj z s)
  | .inr _, _ => 0

section Steps

variable {j : StartLaw} (hj : Starts j) {z : Input × View} (hz : z ∈ support j)
include hj hz

/-- The invariant of the model on the ghost run. -/
theorem inv_ghost (t : AdversarySpec.Domain) (s : GhostState) (hs : GhostInv z s)
    (hinv : Ghost.Inv z.2.secretKey (proj z s))
    (r : AdversarySpec.Range t × GhostState) (hr : r ∈ support ((ghostImpl z.2 t).run s)) :
    Ghost.Inv z.2.secretKey (proj z r.2) := by
  rcases t with w | q
  · have h := ghost_world_support z hs hr
    exact inv_step z.2.publicKey z.2.secretKey (.inl w) (proj z s) hinv (r.1, proj z r.2) h
  · rw [ghostImpl_request, support_map] at hr
    obtain ⟨x, hx, rfl⟩ := hr
    cases hnew : newBinding s.1.1.1 q with
    | none => rw [proj_request_none hj hz hs hnew x hx]; exact hinv
    | some em =>
        obtain ⟨E, -, hinit, -, hleaf, hother, hproj⟩ := proj_request_new hj hz hs hnew x hx
        obtain ⟨hreq', hinit', -⟩ := guardEntry_request z.1.1.2.key z.1.1.1 s.2.1 E
        rw [hproj]
        unfold Ghost.Inv at hinv ⊢
        rw [(counts_entry (hinit'.trans hinit) (by rw [hreq', hleaf]; exact hother)).1]
        exact hinv

/-- The step of `f1` holds on the ghost run. A guarded new binding costs at most its open
potential, and an unguarded one costs nothing. -/
theorem f1_ghost (t : AdversarySpec.Domain) (s : GhostState) (hs : GhostInv z s) :
    ∑' r, Pr{let x ← (ghostImpl z.2 t).run s}[x = r] * f1 z.2.secretKey (proj z r.2) ≤
      f1 z.2.secretKey (proj z s) + liftCost z (cost1 z.2.secretKey) t s := by
  classical
  rcases t with w | q
  · rw [ghost_world_expect z hs]
    exact f1_step _ _ (.inl w) _
  rw [ghost_request_expect z s q (fun s' => f1 z.2.secretKey (proj z s')),
    show liftCost z (cost1 z.2.secretKey) (.inr q) s = 0 from rfl,
    add_zero]
  cases hnew : newBinding s.1.1.1 q with
  | none =>
      exact le_of_eq (tsum_eq_of_support _ _ _ fun x hx => by
        rw [proj_request_none hj hz hs hnew x hx])
  | some em =>
  obtain ⟨e, m⟩ := em
  set sk := z.2.secretKey
  set P := sk.parameter
  set G := guarded z.1.1.2.key z.1.1.1 s.2.1 s.1.1.2.2
  set U := Φ s.1.2 P (toLeafIndex e)
  have hnone := (newBinding_eq_some hnew).1
  have hU : Unsigned G (toLeafIndex e) := hs.unsigned hnone
  have hUle : U ≤ openΦ P s.1.2 G := by
    rw [openΦ]
    refine le_trans (le_of_eq (ite_eq_left hU).symm) (Finset.single_le_sum
      (f := fun e' => if Unsigned G e' then Φ s.1.2 P e' else 0) (fun _ _ => zero_le)
      (Finset.mem_univ (toLeafIndex e)))
  set ev := fun x : ((Option AnswerA × StateE) × SigningCacheTrace) × QueryCache HashSpec =>
    ∃ E ∈ x.1.2, (guardEntry z.1.1.2.key z.1.1.1 s.2.1 E).CachedSelectionCollision sk s.1.2
  refine (tsum_le_add_mul_probEvent _ _
    (N * N * (if PreBad sk G then 1 else 0) + N * (openΦ P s.1.2 G - U)) (N * N) ev
    (fun x hx => ?_)).trans ?_
  · obtain ⟨E, hlist, hinit, -, hleaf, hother, hproj⟩ := proj_request_new hj hz hs hnew x hx
    rw [hproj]
    set E' := guardEntry z.1.1.2.key z.1.1.1 s.2.1 E
    obtain ⟨hreq', hinit', -⟩ := guardEntry_request z.1.1.2.key z.1.1.1 s.2.1 E
    have hother' : ∀ ℓ, E'.request.leafIndex ≠ ℓ → ∀ y,
        x.2 (input P ℓ y) = s.1.2 (input P ℓ y) := by
      rw [hreq', hleaf]; exact hother
    have hΦ : openΦ P x.2 (G ++ [E']) = openΦ P s.1.2 G - U := by
      have h := openΦ_entry (trace := G) hother'
      rw [hreq', hleaf, ite_eq_left hU] at h
      exact ENNReal.eq_sub_of_add_eq (Φ_ne_top _ _ _) h
    unfold f1
    rw [hΦ, add_right_comm]
    refine add_le_add ?_ le_rfl
    show N * N * (if PreBad sk (G ++ [E']) then 1 else 0) ≤ _
    rw [← mul_add]
    refine mul_le_mul' le_rfl ?_
    by_cases h1 : PreBad sk (G ++ [E'])
    · rw [ite_eq_left h1]
      rcases preBad_entry sk h1 with h | ⟨-, h⟩
      · rw [ite_eq_left h]; exact le_self_add
      · have hev : ev x := ⟨E, by simp [hlist], by rwa [hinit', hinit] at h⟩
        rw [ite_eq_left hev]; exact le_add_self
    · rw [ite_eq_right h1]; exact zero_le
  · have hpr : Pr{let x ← (ledgerRequest z.2 s.1.1.1 q).run s.1.2}[ev x] ≤ U * N⁻¹ := by
      by_cases hguess : SeedGuess z.1.1.2.key z.1.1.1 s.2.1
      · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun x _ hev => ?_)
          zero_le
        obtain ⟨E, -, h⟩ := hev
        unfold guardEntry at h
        rw [ite_eq_left hguess] at h
        exact not_cachedSelectionCollision_none _ _ _ h
      · have hkey : s.1.1.1.key = z.1.1.2.key := hs.1.1.2.2.1
        have hfresh : FreshBase s.1.2 s.1.1.1.key e m :=
          freshBase_of_noGuess _ z.1.1.1 _ _ _ hs.2.2.1 hs.2.2.2.1 (by rwa [hkey]) e m hnone
        refine le_trans (prEvent_mono_of_support _ _ _ fun x _ hev => ?_)
          (request_collision_le hs.1.1 hnew hfresh)
        obtain ⟨E, hE, h⟩ := hev
        unfold guardEntry at h
        rw [ite_eq_right hguess] at h
        exact ⟨E, hE, h⟩
    calc _ ≤ N * N * (if PreBad sk G then 1 else 0) + N * (openΦ P s.1.2 G - U) +
          N * N * (U * N⁻¹) := add_le_add le_rfl (mul_le_mul' le_rfl hpr)
      _ = f1 sk (proj z s) := by
          rw [N_mul_N_mul_inv, add_assoc, ← mul_add, tsub_add_cancel_of_le hUle]
          rfl

/-- A request keeps a function of the projected state that the new entries do not change. -/
theorem request_const (F : Ghost.State → ℝ≥0∞) (q : RequestA) (s : GhostState)
    (hs : GhostInv z s)
    (hF : ∀ (E : SigningCacheEntry) (c' : QueryCache HashSpec),
      E.initialCache = s.1.2 → E.finalCache = c' →
      (∀ ℓ, E.request.leafIndex ≠ ℓ → ∀ y,
        c' (input z.2.secretKey.parameter ℓ y) = s.1.2 (input z.2.secretKey.parameter ℓ y)) →
      F ((c', guarded z.1.1.2.key z.1.1.1 s.2.1 s.1.1.2.2 ++ [E]), s.2.2) = F (proj z s)) :
    ∑' r, Pr{let x ← (ghostImpl z.2 (.inr q)).run s}[x = r] * F (proj z r.2) = F (proj z s) := by
  rw [ghost_request_expect z s q (fun s' => F (proj z s'))]
  refine tsum_eq_of_support _ _ _ fun x hx => ?_
  cases hnew : newBinding s.1.1.1 q with
  | none => rw [proj_request_none hj hz hs hnew x hx]
  | some em =>
      obtain ⟨E, -, hinit, hfinal, hleaf, hother, hproj⟩ := proj_request_new hj hz hs hnew x hx
      obtain ⟨hreq', hinit', hfinal'⟩ := guardEntry_request z.1.1.2.key z.1.1.1 s.2.1 E
      rw [hproj]
      exact hF _ _ (hinit'.trans hinit) (hfinal'.trans hfinal) (by rw [hreq', hleaf]; exact hother)

/-- The step of `f2` holds on the ghost run. -/
theorem f2_ghost (t : AdversarySpec.Domain) (s : GhostState) (hs : GhostInv z s) :
    f2 z.2.secretKey (proj z s) + landing * liftCost z (cost1 z.2.secretKey) t s ≤
      ∑' r, Pr{let x ← (ghostImpl z.2 t).run s}[x = r] * f2 z.2.secretKey (proj z r.2) := by
  rcases t with w | q
  · rw [ghost_world_expect z hs]
    exact f2_step _ _ (.inl w) _
  · rw [show liftCost z (cost1 z.2.secretKey) (.inr q) s = 0 from rfl, mul_zero, add_zero,
      request_const hj hz _ q s hs fun E c' hinit _ hother => ?_]
    exact (counts_entry hinit hother).2.2

/-- The step of `f3` holds on the ghost run. -/
theorem f3_ghost (Q : ℕ) (hQ : Q ≤ 2 ^ 127) (t : AdversarySpec.Domain) (s : GhostState)
    (hs : GhostInv z s) (hinv : Ghost.Inv z.2.secretKey (proj z s)) :
    ∑' r, Pr{let x ← (ghostImpl z.2 t).run s}[x = r] * f3 z.2.secretKey Q (proj z r.2) ≤
      f3 z.2.secretKey Q (proj z s) + liftCost z (cost3 z.2.secretKey Q) t s := by
  rcases t with w | q
  · rw [ghost_world_expect z hs]
    exact f3_step _ _ Q hQ (.inl w) _ hinv
  · rw [request_const hj hz _ q s hs fun E c' hinit _ hother => ?_]
    · exact le_self_add
    · unfold f3
      rw [(counts_entry hinit hother).1, (counts_entry hinit hother).2.1]
      rfl

/-- The step of `f4` holds on the ghost run. A new entry keeps the late potential. -/
theorem f4_ghost (t : AdversarySpec.Domain) (s : GhostState) (hs : GhostInv z s) :
    ∑' r, Pr{let x ← (ghostImpl z.2 t).run s}[x = r] * f4 z.2.secretKey (proj z r.2) ≤
      f4 z.2.secretKey (proj z s) + liftCost z (cost4 z.2.secretKey) t s := by
  rcases t with w | q
  · rw [ghost_world_expect z hs]
    exact f4_step _ _ (.inl w) _
  rw [ghost_request_expect z s q (fun s' => f4 z.2.secretKey (proj z s')),
    show liftCost z (cost4 z.2.secretKey) (.inr q) s = 0 from rfl, add_zero]
  refine tsum_le_of_support _ _ _ fun x hx => ?_
  cases hnew : newBinding s.1.1.1 q with
  | none => exact le_of_eq (by rw [proj_request_none hj hz hs hnew x hx])
  | some em =>
      obtain ⟨E, -, hinit, hfinal, hleaf, hother, hproj⟩ := proj_request_new hj hz hs hnew x hx
      obtain ⟨hreq', hinit', hfinal'⟩ := guardEntry_request z.1.1.2.key z.1.1.1 s.2.1 E
      rw [hproj]
      exact mul_le_mul' le_rfl
        (postPot_entry (hfinal'.trans hfinal) (by rw [hreq', hleaf]; exact hother))

end Steps

end LeanXmssStaged.CappedChain
