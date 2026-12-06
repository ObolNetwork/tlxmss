module

public import ThresholdLeanXmssDkg.Proofs.Mpc.HonestExecution.CompleteRerand
public import ThresholdLeanXmssDkg.Proofs.Mpc.Multiplication.AndPeerAfter

/-!
# Completeness of multiplication

The PRSS pads cancel when the product shares are summed. The resulting AND tuple has the product
of the reconstructed operands.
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

variable {ι : Type} [indexDecEq : DecidableEq ι] {hs : OracleSpec ι} [sampleRange : ∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E P : Type}

/-! ## The product of the sums of the operands -/

section Product

variable [Field E] [Algebra Bit E] (K : Constants C E)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- With no split, the shares `MulRep` of all operators sum to the product of the sums of the
operands. -/
private theorem sum_andV (D : Coalition C) (st : C.Party → Option (ExecState C P))
    (x : C.Party → ExecState C P) (hx : ∀ k, st k = some (x k)) (selfK : ∀ k, (x k).ctx.self = k)
    (G : List (ℕ × Affine × Affine)) (gates : ∀ k, andGates (x k) = G) (nosplit : NoSplit st)
    (g : ℕ) :
    ∑ k, andV K (x k) g =
      total D st (fun a T => andX K a T g) * total D st (fun a T => andY K a T g) := by
  have xOf : ∀ k T, k ∈ C.holders T → andX K (x k) T = andX K (x (K.owner T)) T := fun k T hk =>
    andX_congr K ((gates k).trans (gates _).symm)
      (nosplit k (K.owner T) _ _ (hx k) (hx _) T hk (K.owner_held T)).1
  have yOf : ∀ k T, k ∈ C.holders T → andY K (x k) T = andY K (x (K.owner T)) T := fun k T hk =>
    andY_congr K ((gates k).trans (gates _).symm)
      (nosplit k (K.owner T) _ _ (hx k) (hx _) T hk (K.owner_held T)).1
  have tot : ∀ f : ExecState C P → C.Term → ℕ → Bit,
      (∀ k T, k ∈ C.holders T → f (x k) T = f (x (K.owner T)) T) →
      total D st (fun a T => f a T g) = ∑ T, f (x (K.owner T)) T g := by
    intro f hf
    unfold total
    refine Finset.sum_congr rfl fun T _ => ?_
    obtain ⟨i, hs⟩ := supplier_some D T
    rw [hs, Option.bind_some, hx i]
    show f (x i) T g = _
    rw [hf i T (supplier_holds hs)]
  rw [tot (fun a T => andX K a T) xOf, tot (fun a T => andY K a T) yOf, Finset.sum_mul_sum,
    ← Fintype.sum_prod_type', sum_pairs K]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold andV mulRep
  rw [selfK]
  refine Finset.sum_congr rfl fun AB hAB => ?_
  obtain ⟨h1, h2⟩ := K.pairs_held k AB hAB
  rw [xOf k AB.1 h1, yOf k AB.2 h2]

end Product

/-! ## The peer mode -/

section Peer

variable [Field E] [Algebra Bit E] (real : Hash C (OracleComp (unifSpec + hs)))
  (K : Constants C E)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- In an honest run with cached stream values and no split, the new sharing of `and` in the peer
mode sums to the product of the sums of the operands. -/
private theorem peer_total (D : Coalition C) (honest : ∀ i : C.Party, i ∉ D.1)
    (st st' : C.Party → Option (ExecState C P)) (rs : C.Party → Option (PrssOutput C Bit))
    (sent : C.Party → C.Party → Option (Msg E)) (seeds : C.Term → Seed) (pair : C.Pair → Seed)
    (ρ n₀ : ℕ) (w : World hs C) (G : List (ℕ × Affine × Affine))
    (self : ∀ k x, st k = some x → x.ctx.self = k ∧ andGates x = G ∧ x.tuples.length = n₀)
    (live : ∀ k, ∃ x rz, st k = some x ∧ rs k = some rz)
    (cached : ∀ k rz, rs k = some rz → DrawsCached D seeds pair ρ G.length k rz w)
    (nosplit : NoSplit st)
    (new : ∀ j x rz, st j = some x → rs j = some rz →
      st' j = some (andState (hiddenHash real D) K .peer x
        (peerZ (hiddenHash real D) K x rz (peerInbox real K D st rs sent j))))
    (g : ℕ) (hg : g < G.length) :
    total D st' (fun a T => ((a.tuples[n₀]?).map (·.z T g)).getD 0) =
      total D st (fun a T => andX K a T g) * total D st (fun a T => andY K a T g) := by
  have two : ∀ x : Bit, x + x = 0 := fun x => CharTwo.add_self_eq_zero x
  choose x rz hx hr using live
  have notKnown : ∀ T, ¬ KnownTo D.1 T := fun T ⟨i, hi, _⟩ => honest i hi
  set inbox := peerInbox real K D st rs sent
  have same : ∀ i j T, i ∈ C.holders T → j ∈ C.holders T →
      peerZ (hiddenHash real D) K (x i) (rz i) (inbox i) T =
        peerZ (hiddenHash real D) K (x j) (rz j) (inbox j) T :=
    fun i j T hi hj => peerZ_same real K D st rs sent seeds ρ w.2 G
      (fun k x' hx' => ⟨(self k x' hx').1, (self k x' hx').2.1⟩)
      (fun k r _ => by rw [hx k]; rfl) (fun k _ => by rw [hr k]; rfl)
      (fun k rz' hr' T hT hid g hg => (cached k rz' hr').1 T hT hid g hg) i j (x i) (x j) (rz i)
      (rz j) (hx i) (hx j) (hr i) (hr j) T (notKnown T) hi hj
  have selfK : ∀ k, (x k).ctx.self = k := fun k => (self k (x k) (hx k)).1
  have gates : ∀ k, andGates (x k) = G := fun k => (self k (x k) (hx k)).2.1
  have count : ∀ k, andCount (x k) = G.length := fun k => by
    unfold andCount
    rw [gates k]
  have lhs : total D st' (fun a T => ((a.tuples[n₀]?).map (·.z T g)).getD 0) =
      ∑ T, peerZ (hiddenHash real D) K (x (K.owner T)) (rz (K.owner T)) (inbox (K.owner T)) T g := by
    unfold total
    refine Finset.sum_congr rfl fun T _ => ?_
    obtain ⟨i, hs⟩ := supplier_some D T
    rw [hs, Option.bind_some, new i _ _ (hx i) (hr i)]
    simp only [Option.map_some]
    rw [andState_tuples_at K _ (self i (x i) (hx i)).2.2]
    simp only [Option.map_some, Option.getD_some]
    rw [same i (K.owner T) T (supplier_holds hs) (K.owner_held T)]
  have filled : ∀ k, peerZ (hiddenHash real D) K (x (K.owner (K.filled k))) (rz (K.owner (K.filled k)))
      (inbox (K.owner (K.filled k))) (K.filled k) g = peerU K (x k) (rz k) g := by
    intro k
    rw [same _ k _ (K.owner_held _) (K.filled_held k)]
    unfold peerZ
    have held : ¬ ((x k).ctx.self ∉ C.holders (K.filled k) ∨ andCount (x k) ≤ g) := by
      rw [selfK, count]
      simp [K.filled_held k, hg]
    have single : Finset.univ.filter (fun j : C.Party => K.filled j = K.filled k) = {k} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => K.filled.injective h, fun h => h ▸ rfl⟩
    have hmem : K.filled k ∈ filledTerms K := Finset.mem_map.2 ⟨k, Finset.mem_univ k, rfl⟩
    rw [ite_eq_right held, ite_eq_left hmem, single, Finset.sum_singleton, selfK, ite_eq_left rfl]
  have unfilled : ∀ T, T ∉ filledTerms K →
      peerZ (hiddenHash real D) K (x (K.owner T)) (rz (K.owner T)) (inbox (K.owner T)) T g =
        (rz (K.owner T)).1 T g := by
    intro T hf
    unfold peerZ
    have held : ¬ ((x (K.owner T)).ctx.self ∉ C.holders T ∨ andCount (x (K.owner T)) ≤ g) := by
      rw [selfK, count]
      simp [K.owner_held T, hg]
    rw [ite_eq_right held, ite_eq_right hf]
  have splitSum := Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ filledTerms K)
    (fun T => peerZ (hiddenHash real D) K (x (K.owner T)) (rz (K.owner T)) (inbox (K.owner T)) T g)
  have filt : Finset.univ.filter (· ∈ filledTerms K) = filledTerms K := by
    ext T
    simp
  have fsum : ∑ T ∈ filledTerms K,
      peerZ (hiddenHash real D) K (x (K.owner T)) (rz (K.owner T)) (inbox (K.owner T)) T g =
      ∑ k, peerZ (hiddenHash real D) K (x (K.owner (K.filled k))) (rz (K.owner (K.filled k)))
        (inbox (K.owner (K.filled k))) (K.filled k) g := by
    unfold filledTerms
    exact Finset.sum_map _ _ _
  rw [filt, fsum] at splitSum
  rw [lhs, ← splitSum, ← sum_andV K D st x hx selfK G gates nosplit g]
  simp only [filled]
  rw [Finset.sum_congr rfl fun T hT => unfilled T (Finset.mem_filter.1 hT).2]
  unfold peerU
  simp only [selfK, Finset.sum_add_distrib]
  have pairs : ∑ k : C.Party, ∑ j ∈ Finset.univ.erase k, (rz k).2 j g = 0 := by
    refine sum_offDiag_symm _ fun k j hkj => ?_
    have h1 := (cached k (rz k) (hr k)).2 j (Ne.symm hkj) ⟨honest _, honest _⟩ g hg
    have h2 := (cached j (rz j) (hr j)).2 k hkj ⟨honest _, honest _⟩ g hg
    rw [pairOf_comm' k j hkj] at h1
    exact Option.some.inj (h1.symm.trans h2)
  have terms : ∑ k : C.Party, ∑ T ∈ Finset.univ.filter (fun T => T ∉ filledTerms K ∧
      K.owner T = k), (rz k).1 T g =
      ∑ T ∈ Finset.univ.filter (fun T => T ∉ filledTerms K), (rz (K.owner T)).1 T g := by
    rw [← Finset.sum_fiberwise (Finset.univ.filter (fun T => T ∉ filledTerms K)) K.owner
      (fun T => (rz (K.owner T)).1 T g)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.filter_filter]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [(Finset.mem_filter.1 hT).2.2]
  rw [pairs, terms, add_zero, add_assoc, two, add_zero]

end Peer

/-! ## The step after the depth -/

section Skip

variable [Field E] [Algebra Bit E] (real : Hash C (OracleComp (unifSpec + hs)))

/-- After the depth, `and` keeps the completeness invariant. -/
private theorem Run.completeInv_skip (R : Run C P) {σ : Type} {pre : Program P} {s : Sym}
    (hsym : pre.symFrom Sym.start = some s) (hst : s.stage = .inputs ∨ s.stage = .layers)
    (hd : ¬ s.layers < depth s.circuits) (c : Cut C P (World hs C) σ)
    (inv : R.CompleteInv real σ pre c) :
    R.CompleteInv real σ (pre ++ [.and]) (mapCut R.D skipStep c) := by
  obtain ⟨corrupt, s₀, hs₀, sched, fresh, cs, hcs, good⟩ := inv
  obtain rfl : s₀ = s := Option.some.inj (hs₀.symm.trans hsym)
  have label : R.label (pre ++ [Instr.and]) = R.label pre := by
    rw [R.label_and hs₀, ite_eq_right hd, add_zero]
  have next : (Instr.and : Instr P).next s₀ =
      some { s₀ with stage := .layers, layers := s₀.layers + 1 } := by
    simp [Instr.next, hst]
  have settled : Settled (mapCut R.D skipStep c).2 (R.clearReal real (pre ++ [.and]))
      (andClear cs) := by
    show Settled c.2 _ _
    rw [Run.clearReal_append]
    exact hcs.bind (by rw [clearStep_and]; exact Settled.of_pure _ _)
  refine ⟨fun i hi => by simp [mapCut, hi], _, symFrom_append_single hs₀ next,
    fun j a' h => ?_, by rw [label]; exact fresh, andClear cs, settled, fun hf => ?_⟩
  · obtain ⟨_, a, ha, rfl⟩ := mapCut_some h
    rw [label]
    exact (sched j a ha).skip hst hd
  rw [andClear_failed] at hf
  obtain ⟨clean, hcirc, hcorr, hpub⟩ := good hf
  have hl : cs.layer = s₀.layers :=
    clearFrom_layer _ _ _ pre _ cs _ s₀ hcs hs₀ (fun _ => rfl) hf
  have eq : andClear cs = { cs with layer := cs.layer + 1 } := by
    unfold andClear
    rw [ite_eq_right (by simp [hf]), ite_eq_right (by rw [hl, hcirc]; exact hd)]
  rw [eq]
  have clean' : Clean R.D (mapCut R.D skipStep c).1.2 := by
    refine ⟨fun i hi => by simpa [mapCut, hi] using clean.1 i hi, fun T => ?_,
      fun i j a' b' ha' hb' T hi hj => ?_, fun k g => ?_⟩
    · rw [supplied_mapCut, Option.isSome_map]
      exact clean.2.1 T
    · obtain ⟨_, a, ha, rfl⟩ := mapCut_some ha'
      obtain ⟨_, b, hb, rfl⟩ := mapCut_some hb'
      exact clean.2.2.1 i j a b ha hb T hi hj
    · have h := clean.2.2.2 k g
      simp only [deviation, total_mapCut] at h ⊢
      exact h
  refine ⟨clean', hcirc, fun _ => ?_, fun j a' h => ?_⟩
  · obtain ⟨hw, _, hlen, hcopy⟩ := hcorr clean
    refine ⟨fun k w => by rw [total_mapCut]; exact hw k w, fun h' => by simp at h', hlen,
      fun k T a hk ha => ?_⟩
    rw [supplied_mapCut] at ha
    obtain ⟨a₀, ha₀, rfl⟩ := Option.map_eq_some_iff.1 ha
    exact hcopy k T a₀ hk ha₀
  · obtain ⟨_, a, ha, rfl⟩ := mapCut_some h
    exact hpub j a ha

end Skip

/-! ## The step in the peer mode -/

section PeerStep

variable [Field E] [Algebra Bit E] (real : Hash C (OracleComp (unifSpec + hs)))
  (K : Constants C E)

/-- The AND step preserves the schedule, stream freshness and clear evaluation. From a clean
cut, liveness and a correct product in the appended tuple give a clean cut with the clear
values. -/
private theorem andStep_complete (R : Run C P) (empty : R.D = noCoalition) {σ : Type} {pre : Program P}
    {s₀ : Sym} (hs₀ : pre.symFrom Sym.start = some s₀)
    (hst : s₀.stage = .inputs ∨ s₀.stage = .layers) (hd : s₀.layers < depth s₀.circuits)
    (mode : ReshareMode) (c : Cut C P (World hs C) σ)
    (sched : ∀ j a, c.1.2 j = some a →
      Scheduled s₀ (R.label pre) (contextOf j (keysOn R.param R.dealing.seed R.dealing.pair j)) a)
    (cs : ClearState P) (hcs : Settled c.2 (R.clearReal real pre) cs)
    (good : cs.failed = false → Clean R.D c.1.2 ∧ cs.circuits = s₀.circuits ∧
      Correct R.D c.1.2 s₀ cs.wires cs.pending.1 ∧ ∀ j a, c.1.2 j = some a → a.pub = cs.pub)
    (st' : C.Party → Option (ExecState C P)) (w : World hs C) (hw : c.2 ≤ w)
    (freshW : FreshFrom R (R.label (pre ++ [.and])) w)
    (new : ∀ j a', st' j = some a' → ∃ x z, c.1.2 j = some x ∧
      a' = andState (hiddenHash real R.D) K mode x z)
    (cleanAfter : cs.failed = false → Clean R.D st') (state : σ) :
    R.CompleteInv real σ (pre ++ [.and]) ((state, st'), w) := by
  have honest : ∀ i : C.Party, i ∉ R.D.1 := fun i => by simp [empty, noCoalition]
  have next : (Instr.and : Instr P).next s₀ =
      some { s₀ with stage := .layers, layers := s₀.layers + 1 } := by
    simp [Instr.next, hst]
  have label := R.label_and_lt (P := P) hs₀ hd
  have settled : Settled w (R.clearReal real (pre ++ [.and])) (andClear cs) := by
    rw [Run.clearReal_append]
    exact (hcs.mono hw).bind (by rw [clearStep_and]; exact Settled.of_pure _ _)
  refine ⟨fun i hi => absurd hi (honest i), _, symFrom_append_single hs₀ next,
    fun j a' h => ?_, freshW, andClear cs, settled, fun hf => ?_⟩
  · obtain ⟨x, z, hx, rfl⟩ := new j a' h
    rw [label]
    exact (sched j x hx).and _ K hst hd mode z
  rw [andClear_failed] at hf
  obtain ⟨clean, hcirc, hcorr, hpub⟩ := good hf
  have hl : cs.layer = s₀.layers :=
    clearFrom_layer _ _ _ pre _ cs _ s₀ hcs hs₀ (fun _ => rfl) hf
  have eq : andClear cs = { cs with
      wires := layerEval (layerGates s₀.circuits s₀.layers) cs.wires
      shadow := layerEval (layerGates s₀.circuits s₀.layers) cs.shadow
      layer := cs.layer + 1 } := by
    unfold andClear
    rw [ite_eq_right (by simp [hf]), ite_eq_left (by rw [hl, hcirc]; exact hd), hl, hcirc]
  rw [eq]
  have len : ∀ j x, c.1.2 j = some x → x.tuples.length = s₀.tupleCounts.length := fun j x hx => by
    have := congrArg List.length (sched j x hx).2.2.2.2.1
    simpa using this
  refine ⟨cleanAfter hf, hcirc, andNew_correct _ K R.D c.1.2 st' s₀ new
    (fun j x hx => ⟨(sched j x hx).andGates, len j x hx, (sched j x hx).2.2.1⟩)
    (fun _ => clean) hcorr, fun j a' h => ?_⟩
  obtain ⟨x, z, hx, rfl⟩ := new j a' h
  exact hpub j x hx

/-- A cut of new states of `and` over all operators of a clean cut with no corrupt operator is
clean when the new copies of each term agree and the new tuple has no additive error. -/
private theorem andNew_clean_forward
    {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
    {C : Committee} {E : Type} {P : Type} [Field E] [Algebra Bit E]
    (real : Hash C (OracleComp (unifSpec + hs))) (K : Constants C E) (D : Coalition C) (honest : ∀ i : C.Party, i ∉ D.1)
    (mode : ReshareMode) (st st' : C.Party → Option (ExecState C P)) (n₀ : ℕ)
    (z : C.Party → Shares C Bit)
    (hst' : ∀ j x, st j = some x → st' j = some (andState (hiddenHash real D) K mode x (z j)))
    (old : ∀ j x, st j = some x → x.ctx.self = j ∧ x.tuples.length = n₀)
    (gates : ∀ i j x y, st i = some x → st j = some y → andGates x = andGates y)
    (clean : Clean D st)
    (zsame : ∀ i j T, i ∈ C.holders T → j ∈ C.holders T → z i T = z j T)
    (newTuple : ∀ g, total D st' (fun a T => ((a.tuples[n₀]?).map (·.z T g)).getD 0) =
      total D st (fun a T => andX K a T g) * total D st (fun a T => andY K a T g)) :
    Clean D st' := by
  have two : ∀ x : Bit, x + x = 0 := fun x => CharTwo.add_self_eq_zero x
  have live : ∀ j, ∃ x, st j = some x := fun j => Option.isSome_iff_exists.1 (clean.1 j (honest j))
  have liveNew : AllLive D st' := fun j _ => by
    obtain ⟨x, hx⟩ := live j
    rw [hst' j x hx]
    rfl
  have keep : ∀ (F : ExecState C P → C.Term → Bit) (F' : ExecState C P → C.Term → Bit),
      (∀ j x T, st j = some x → F (andState (hiddenHash real D) K mode x (z j)) T = F' x T) →
      total D st' F = total D st F' := by
    intro F F' hF
    have h := total_add D st' st F F' (fun _ => 0) liveNew clean.1 (fun i _ T _ a' x ha' hx => by
      rw [hst' i x hx] at ha'
      obtain rfl := Option.some.inj ha'
      rw [hF i x T hx, add_zero])
    simpa using h
  refine ⟨liveNew, supplied_of_live liveNew, fun i j a' b' ha' hb' T hiT hjT => ?_, fun k g => ?_⟩
  · obtain ⟨x, hx⟩ := live i
    obtain ⟨y, hy⟩ := live j
    rw [hst' i x hx] at ha'
    rw [hst' j y hy] at hb'
    obtain rfl := Option.some.inj ha'
    obtain rfl := Option.some.inj hb'
    exact sameAt_andState (hiddenHash real D) K (clean.2.2.1 i j x y hx hy T hiT hjT)
      (by rw [(old i x hx).1, (old j y hy).1]; exact ⟨fun _ => hjT, fun _ => hiT⟩)
      (gates i j x y hx hy) mode (z i) (z j) (zsame i j T hiT hjT)
  rcases lt_trichotomy k n₀ with hk | rfl | hk
  · have step : ∀ F : Tuple C → C.Term → Bit,
        total D st' (fun a T => ((a.tuples[k]?).map (F · T)).getD 0) =
        total D st (fun a T => ((a.tuples[k]?).map (F · T)).getD 0) := fun F =>
      keep _ _ fun j x T hx => by
        rw [andState_tuples_lt K _ (by rw [(old j x hx).2]; exact hk)]
    have d := clean.2.2.2 k g
    unfold deviation at d ⊢
    rw [step (fun τ T => τ.z T g), step (fun τ T => τ.x T g), step (fun τ T => τ.y T g)]
    exact d
  · have hx : total D st' (fun a T => ((a.tuples[k]?).map (·.x T g)).getD 0) =
        total D st (fun a T => andX K a T g) := keep _ _ fun j x T hx => by
      rw [andState_tuples_at K _ (old j x hx).2]
      rfl
    have hy : total D st' (fun a T => ((a.tuples[k]?).map (·.y T g)).getD 0) =
        total D st (fun a T => andY K a T g) := keep _ _ fun j x T hx => by
      rw [andState_tuples_at K _ (old j x hx).2]
      rfl
    unfold deviation
    rw [hx, hy, newTuple, two]
  · have zero : ∀ F : Tuple C → C.Term → Bit,
        total D st' (fun a T => ((a.tuples[k]?).map (F · T)).getD 0) = 0 := fun F => by
      rw [keep _ (fun _ _ => 0) fun j x T hx => by
        rw [andState_tuples_gt K _ (by rw [(old j x hx).2]; exact hk)]; rfl]
      exact total_eq_zero D st fun _ _ _ _ => rfl
    unfold deviation
    rw [zero, zero, zero]
    ring

/-- The lemma of `and` for completeness in the peer mode, with no error. -/
private theorem completeStep_and_peer : CompleteStep real K .peer (P := P) .and fun _ => 0 := by
  intro R _ empty s s' pre next _ hsym net hnet (c : Cut C P (World hs C) net.State) inv fuel hfuel
  have inv₀ := inv
  obtain ⟨corrupt, s₀, hs₀, sched, fresh, cs, hcs, good⟩ := inv
  obtain rfl : s₀ = s := Option.some.inj (hs₀.symm.trans hsym)
  have hn : (s₀.stage = .inputs ∨ s₀.stage = .layers) ∧
      ({ s₀ with stage := Stage.layers, layers := s₀.layers + 1 } : Sym) = s' := by
    simpa [Instr.next] using next
  obtain ⟨hst, rfl⟩ := hn
  have honest : ∀ i : C.Party, i ∉ R.D.1 := fun i => by simp [empty, noCoalition]
  show Pr{let c' ← (phase worldRoles R.D net fuel
      (Program.exec (hiddenHash real R.D) K .peer none [.and]) c)}[
        ¬ R.CompleteInv real net.State (pre ++ [.and]) c'] ≤ 0
  by_cases hd : s₀.layers < depth s₀.circuits
  swap
  · rw [phase_local_on R.D net fuel _ skipStep c (fun i a ha => exec_and_skip _ K .peer none a
      (by rw [(sched i a ha).circuits, (sched i a ha).2.2.2.1]; exact hd))]
    have h := R.completeInv_skip real hs₀ hst hd c inv₀
    simp [h]
  have one : 1 ≤ fuel := by
    have h := hfuel
    have lt : s₀.layers < s₀.depth := lt_of_lt_of_le hd (depth_circuits_le s₀)
    simp only [Program.rounds, Program.sumFrom, Instr.rounds, next, lt, ite_true] at h
    simpa [ReshareMode.rounds] using h
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
  rw [phase_oneRound_on R.D net k _ (andLoc (E := E) real R.D)
      (peerOut (hiddenHash real R.D) K) (fun s r inbox => pure (peerPost real K R.D s r inbox)) c
      (fun i x hx => exec_and_peer (hiddenHash real R.D) K none x
        (by rw [(sched i x hx).circuits, (sched i x hx).2.2.2.1]; exact hd))]
  refine le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => not_not.2 ?_)
  subst hnet
  unfold roundForm at hz
  rw [StateT.run_bind] at hz
  simp only [support_bind, Set.mem_iUnion] at hz
  obtain ⟨a, ha, hz⟩ := hz
  set G := layerGates s₀.circuits s₀.layers
  have schedOf : ∀ i x, c.1.2 i = some x →
      x.ctx = contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i) ∧
        x.run.label = R.label pre ∧ andCount x = G.length := fun i x hx =>
    ⟨(sched i x hx).1, (sched i x hx).2.2.2.2.2.2.2.1, (sched i x hx).andCount⟩
  obtain ⟨grow, draws⟩ := drawLocals_facts (E := E) real R.D R.dealing.seed R.dealing.pair
    (R.label pre) G.length andCount c.1.2 schedOf c.2 a ha
  have tr := roundRest_transports (E := E) R.D honestNet (andLoc (E := E) real R.D)
    (peerOut (hiddenHash real R.D) K) (peerPost real K R.D) c.1.1 c.1.2 c.1.2
    a.1 a.1 a.2 a.2 Iff.rfl rfl rfl
  obtain ⟨_, _, hcase⟩ := transports_zero_support tr z hz
  have label := R.label_and_lt (P := P) hs₀ hd
  have freshAfter : ∀ h' : hs.QueryCache,
      FreshFrom R (R.label (pre ++ [.and])) ((h', a.2.2) : World hs C) := by
    intro h' x hx win
    rw [label]
    rcases grow.2 x hx with h | h
    · have := fresh x h win
      omega
    · omega
  have liveDraws : cs.failed = false → ∀ k, ∃ x rz, c.1.2 k = some x ∧ a.1 k = some rz := by
    intro hf k
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((good hf).1.1 k (honest k))
    obtain ⟨rz, hrz, -⟩ := (draws k).2 x hx (honest k)
    exact ⟨x, rz, hx, hrz⟩
  rcases hcase with ⟨dead, rfl, -⟩ | ⟨state', sent, h', hle, rfl, -⟩
  · refine andStep_complete real K R empty hs₀ hst hd .peer c sched cs hcs good _ a.2 grow.1
      (freshAfter a.2.1) (fun _ _ h => by cases h) (fun hf => ?_) c.1.1
    obtain ⟨i₀, hi₀⟩ := exists_honest R.D
    obtain ⟨x, rz, _, hrz⟩ := liveDraws hf i₀
    rw [dead i₀ hi₀] at hrz
    cases hrz
  have hw : c.2 ≤ ((h', a.2.2) : World hs C) := grow.1.trans ⟨hle, le_rfl⟩
  refine andStep_complete real K R empty hs₀ hst hd .peer c sched cs hcs good _ _ hw
    (freshAfter h') (fun j a' h => ?_) (fun hf => ?_) state'
  · obtain ⟨_, x, rz, hx, _, _, rfl⟩ := peerNew_some h
    exact ⟨x, _, hx, rfl⟩
  obtain ⟨clean, -⟩ := good hf
  choose x rz hx hr using liveDraws hf
  have cached : ∀ k r, a.1 k = some r →
      DrawsCached R.D R.dealing.seed R.dealing.pair (R.label pre) G.length k r a.2 := by
    intro k r hrk
    obtain ⟨r', h1, h2⟩ := (draws k).2 (x k) (hx k) (honest k)
    rw [hrk] at h1
    obtain rfl := Option.some.inj h1
    exact h2
  have newOf : ∀ j x' rz', c.1.2 j = some x' → a.1 j = some rz' →
      peerNew real K R.D c.1.2 a.1 sent j = some (andState (hiddenHash real R.D) K .peer x'
        (peerZ (hiddenHash real R.D) K x' rz' (peerInbox real K R.D c.1.2 a.1 sent j))) := by
    intro j x' rz' hx' hr'
    refine peerNew_of (honest j) hx' hr' (List.any_eq_false.2 fun k _ => ?_)
    rw [peerInbox_honest (honest k) (hx k) (hr k), peerOut_isAbort]
    simp
  have selfOf : ∀ k y, c.1.2 k = some y → y.ctx.self = k ∧ andGates y = G ∧
      y.tuples.length = s₀.tupleCounts.length := fun k y hy => by
    refine ⟨by rw [(sched k y hy).1]; rfl, (sched k y hy).andGates, ?_⟩
    have := congrArg List.length (sched k y hy).2.2.2.2.1
    simpa using this
  refine andNew_clean_forward real K R.D honest .peer c.1.2 _ s₀.tupleCounts.length
    (fun j => peerZ (hiddenHash real R.D) K (x j) (rz j) (peerInbox real K R.D c.1.2 a.1 sent j))
    (fun j y hy => by
      obtain rfl := Option.some.inj ((hx j).symm.trans hy)
      exact newOf j _ _ (hx j) (hr j))
    (fun j y hy => ⟨(selfOf j y hy).1, (selfOf j y hy).2.2⟩)
    (fun i j y y' hy hy' => by rw [(selfOf i y hy).2.1, (selfOf j y' hy').2.1]) clean
    (fun i j T hi hj => peerZ_same real K R.D c.1.2 a.1 sent R.dealing.seed (R.label pre) a.2.2 G
      (fun k y hy => ⟨(selfOf k y hy).1, (selfOf k y hy).2.1⟩)
      (fun k r _ => by rw [hx k]; rfl) (fun k _ => by rw [hr k]; rfl)
      (fun k r hrk T hT hid g hg => (cached k r hrk).1 T hT hid g hg) i j (x i) (x j) (rz i)
      (rz j) (hx i) (hx j) (hr i) (hr j) T (fun ⟨l, hl, _⟩ => honest l hl) hi hj) fun g => ?_
  by_cases hg : g < G.length
  · exact peer_total real K R.D honest c.1.2 _ a.1 sent R.dealing.seed R.dealing.pair
      (R.label pre) s₀.tupleCounts.length a.2 G selfOf (fun k => ⟨x k, rz k, hx k, hr k⟩) cached
      clean.2.2.1 (fun j y r hy hr' => newOf j y r hy hr') g hg
  · have count : ∀ k y, c.1.2 k = some y → andCount y ≤ g := fun k y hy => by
      rw [(schedOf k y hy).2.2]
      omega
    rw [total_eq_zero R.D c.1.2 fun j y hy T => andX_ge K (count j y hy) T, zero_mul]
    refine total_eq_zero R.D _ fun j a' ha' T => ?_
    obtain ⟨_, y, r, hy, _, _, rfl⟩ := peerNew_some ha'
    rw [andState_tuples_at K _ (selfOf j y hy).2.2]
    show peerZ (hiddenHash real R.D) K y r _ T g = 0
    unfold peerZ
    simp [count j y hy]

end PeerStep

/-! ## The collector mode -/

section Collector

variable [Field E] [Algebra Bit E] (real : Hash C (OracleComp (unifSpec + hs)))
  (K : Constants C E)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- With no abort frame in the first inbox, an honest operator with draws passes the first
round. -/
private theorem andMids_of {D : Coalition C} {st : C.Party → Option (ExecState C P)}
    {rs : C.Party → Option (PrssOutput C Bit)} {sent1 : C.Party → C.Party → Option (Msg E)}
    {j : C.Party} {rz : PrssOutput C Bit} (hj : j ∉ D.1) (hr : rs j = some rz)
    (ab : (C.parties.any fun k => Msg.isAbort (andInbox1 real K D st rs sent1 j k)) = false) :
    andMids real K D st rs sent1 j = some (rz, andInbox1 real K D st rs sent1 j) := by
  unfold andMids firstMids midOf
  simp only [hr]
  rw [ite_eq_right hj]
  exact ite_eq_right (Bool.eq_false_iff.1 ab)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- In an honest run with cached stream values and no split, the new sharing of `and` in the
collector mode sums to the product of the sums of the operands. -/
private theorem collector_total (D : Coalition C) (honest : ∀ i : C.Party, i ∉ D.1)
    (st st' : C.Party → Option (ExecState C P)) (rs : C.Party → Option (PrssOutput C Bit))
    (sent1 sent2 : C.Party → C.Party → Option (Msg E)) (seeds : C.Term → Seed)
    (pair : C.Pair → Seed) (ρ n₀ : ℕ) (w : World hs C) (G : List (ℕ × Affine × Affine))
    (self : ∀ k x, st k = some x → x.ctx.self = k ∧ andGates x = G ∧ x.tuples.length = n₀)
    (live : ∀ k, ∃ x rz, st k = some x ∧ rs k = some rz)
    (cached : ∀ k rz, rs k = some rz → DrawsCached D seeds pair ρ G.length k rz w)
    (nosplit : NoSplit st)
    (new : ∀ j x rz, st j = some x → rs j = some rz →
      st' j = some (andState (hiddenHash real D) K .collector x
        (andZ K x rz (andInbox1 real K D st rs sent1 j) (andInbox2 real K D st rs sent1 sent2 j))))
    (g : ℕ) (hg : g < G.length) :
    total D st' (fun a T => ((a.tuples[n₀]?).map (·.z T g)).getD 0) =
      total D st (fun a T => andX K a T g) * total D st (fun a T => andY K a T g) := by
  have two : ∀ x : Bit, x + x = 0 := fun x => CharTwo.add_self_eq_zero x
  choose x rz hx hr using live
  have notKnown : ∀ T, ¬ KnownTo D.1 T := fun T ⟨i, hi, _⟩ => honest i hi
  set in1 := andInbox1 real K D st rs sent1
  set in2 := andInbox2 real K D st rs sent1 sent2
  have selfK : ∀ k, (x k).ctx.self = k := fun k => (self k (x k) (hx k)).1
  have gates : ∀ k, andGates (x k) = G := fun k => (self k (x k) (hx k)).2.1
  have count : ∀ k, andCount (x k) = G.length := fun k => by
    unfold andCount
    rw [gates k]
  have mids : ∀ k, andMids real K D st rs sent1 k = some (rz k, in1 k) := fun k =>
    andMids_of real K (honest k) (hr k) (List.any_eq_false.2 fun l _ => by
      rw [andInbox1_honest (honest l) (hx l) (hr l), andOut1_isAbort]
      simp)
  have same : ∀ i j T, i ∈ C.holders T → j ∈ C.holders T →
      andZ K (x i) (rz i) (in1 i) (in2 i) T = andZ K (x j) (rz j) (in1 j) (in2 j) T :=
    fun i j T hi hj => andZ_same real K D st rs sent1 sent2 seeds ρ w.2 G
      (fun k x' hx' => ⟨(self k x' hx').1, (self k x' hx').2.1⟩)
      (fun k r _ => by rw [hx k]; rfl) (fun k _ => by rw [mids k]; rfl)
      (fun k rz' hr' T hT hid g hg => (cached k rz' hr').1 T hT hid g hg) i j (x i) (x j) (rz i)
      (rz j) (hx i) (hx j) (hr i) (hr j) T (notKnown T) hi hj
  set zval : C.Term → Bit := fun T =>
    andZ K (x (K.owner T)) (rz (K.owner T)) (in1 (K.owner T)) (in2 (K.owner T)) T g
  have lhs : total D st' (fun a T => ((a.tuples[n₀]?).map (·.z T g)).getD 0) = ∑ T, zval T := by
    unfold total
    refine Finset.sum_congr rfl fun T _ => ?_
    obtain ⟨i, hs⟩ := supplier_some D T
    rw [hs, Option.bind_some, new i _ _ (hx i) (hr i)]
    simp only [Option.map_some]
    rw [andState_tuples_at K _ (self i (x i) (hx i)).2.2]
    simp only [Option.map_some, Option.getD_some]
    rw [same i (K.owner T) T (supplier_holds hs) (K.owner_held T)]
  set κ := (K.collector g).2
  set Ts := (K.collector g).1
  have star : zval Ts = andSum K (x κ) (rz κ) (in1 κ) g := by
    show andZ K _ _ _ _ Ts g = _
    rw [same _ κ Ts (K.owner_held Ts) (K.collector_held g)]
    unfold andZ
    have held : ¬ ((x κ).ctx.self ∉ C.holders Ts ∨ andCount (x κ) ≤ g) := by
      have hκ : κ ∈ C.holders Ts := K.collector_held g
      rw [selfK, count]
      simp [hκ, hg]
    rw [ite_eq_right held, ite_eq_left rfl, selfK, ite_eq_left rfl]
  have other : ∀ T, T ≠ Ts → zval T = (rz (K.owner T)).1 T g := by
    intro T hT
    show andZ K _ _ _ _ T g = _
    unfold andZ
    have held : ¬ ((x (K.owner T)).ctx.self ∉ C.holders T ∨ andCount (x (K.owner T)) ≤ g) := by
      rw [selfK, count]
      simp [K.owner_held T, hg]
    rw [ite_eq_right held, ite_eq_right hT]
  have sumAt : andSum K (x κ) (rz κ) (in1 κ) g = ∑ j, andU K (x j) (rz j) g := by
    unfold andSum
    rw [selfK, ← Finset.add_sum_erase _ _ (Finset.mem_univ κ)]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have ne : j ≠ κ := Finset.ne_of_mem_erase hj
    have hgc : g ∈ collectedBy K G.length κ :=
      List.mem_filter.2 ⟨List.mem_range.2 hg, by simp [κ]⟩
    rw [show in1 κ j = andOut1 K (x j) (rz j) κ from andInbox1_honest (honest j) (hx j) (hr j)]
    unfold andOut1
    simp only [selfK, count]
    rw [ite_eq_left (Ne.symm ne)]
    exact bitAt_map_idxOf _ _ hgc
  rw [lhs, ← Finset.add_sum_erase _ _ (Finset.mem_univ Ts), star, sumAt,
    Finset.sum_congr rfl fun T hT => other T (Finset.ne_of_mem_erase hT),
    ← sum_andV K D st x hx selfK G gates nosplit g]
  unfold andU
  simp only [selfK, Finset.sum_add_distrib]
  have pairs : ∑ k : C.Party, ∑ j ∈ Finset.univ.erase k, (rz k).2 j g = 0 := by
    refine sum_offDiag_symm _ fun k j hkj => ?_
    have h1 := (cached k (rz k) (hr k)).2 j (Ne.symm hkj) ⟨honest _, honest _⟩ g hg
    have h2 := (cached j (rz j) (hr j)).2 k hkj ⟨honest _, honest _⟩ g hg
    rw [pairOf_comm' k j hkj] at h1
    exact Option.some.inj (h1.symm.trans h2)
  have terms : ∑ k : C.Party, ∑ T ∈ Finset.univ.filter (fun T => T ≠ Ts ∧ K.owner T = k),
      (rz k).1 T g = ∑ T ∈ Finset.univ.erase Ts, (rz (K.owner T)).1 T g := by
    rw [← Finset.filter_ne' Finset.univ Ts, ← Finset.sum_fiberwise
      (Finset.univ.filter (fun T => T ≠ Ts)) K.owner (fun T => (rz (K.owner T)).1 T g)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.filter_filter]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [(Finset.mem_filter.1 hT).2.2]
  rw [pairs, terms, add_zero, add_assoc, two, add_zero]

/-- The lemma of `and` for completeness in the collector mode, with no error. -/
private theorem completeStep_and_collector :
    CompleteStep real K .collector (P := P) .and fun _ => 0 := by
  intro R _ empty s s' pre next _ hsym net hnet (c : Cut C P (World hs C) net.State) inv fuel hfuel
  have inv₀ := inv
  obtain ⟨corrupt, s₀, hs₀, sched, fresh, cs, hcs, good⟩ := inv
  obtain rfl : s₀ = s := Option.some.inj (hs₀.symm.trans hsym)
  have hn : (s₀.stage = .inputs ∨ s₀.stage = .layers) ∧
      ({ s₀ with stage := Stage.layers, layers := s₀.layers + 1 } : Sym) = s' := by
    simpa [Instr.next] using next
  obtain ⟨hst, rfl⟩ := hn
  have honest : ∀ i : C.Party, i ∉ R.D.1 := fun i => by simp [empty, noCoalition]
  show Pr{let c' ← (phase worldRoles R.D net fuel
      (Program.exec (hiddenHash real R.D) K .collector none [.and]) c)}[
        ¬ R.CompleteInv real net.State (pre ++ [.and]) c'] ≤ 0
  by_cases hd : s₀.layers < depth s₀.circuits
  swap
  · rw [phase_local_on R.D net fuel _ skipStep c (fun i a ha => exec_and_skip _ K .collector none a
      (by rw [(sched i a ha).circuits, (sched i a ha).2.2.2.1]; exact hd))]
    have h := R.completeInv_skip real hs₀ hst hd c inv₀
    simp [h]
  have two : 2 ≤ fuel := by
    have h := hfuel
    have lt : s₀.layers < s₀.depth := lt_of_lt_of_le hd (depth_circuits_le s₀)
    simp only [Program.rounds, Program.sumFrom, Instr.rounds, next, lt, ite_true] at h
    simpa [ReshareMode.rounds] using h
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 2 := ⟨fuel - 2, by omega⟩
  rw [phase_twoRound R.D net k _ (andLoc (E := E) real R.D) (andOut1 K) (andOut2 K)
      (fun s m inbox2 => pure (andPost real K R.D s m inbox2)) c
      (fun i x hx => exec_and_collector (hiddenHash real R.D) K none x
        (by rw [(sched i x hx).circuits, (sched i x hx).2.2.2.1]; exact hd))]
  refine le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => not_not.2 ?_)
  subst hnet
  rw [StateT.run_bind] at hz
  simp only [support_bind, Set.mem_iUnion] at hz
  obtain ⟨a, ha, hz⟩ := hz
  set G := layerGates s₀.circuits s₀.layers
  have schedOf : ∀ i x, c.1.2 i = some x →
      x.ctx = contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i) ∧
        x.run.label = R.label pre ∧ andCount x = G.length := fun i x hx =>
    ⟨(sched i x hx).1, (sched i x hx).2.2.2.2.2.2.2.1, (sched i x hx).andCount⟩
  obtain ⟨grow, draws⟩ := drawLocals_facts (E := E) real R.D R.dealing.seed R.dealing.pair
    (R.label pre) G.length andCount c.1.2 schedOf c.2 a ha
  have tr := twoRest_transports (E := E) R.D honestNet (andLoc (E := E) real R.D) (andOut1 K)
    (andOut2 K) (andPost real K R.D) c.1.1 c.1.2 c.1.2 a.1 a.1 a.2 a.2 Iff.rfl rfl rfl
    (fun _ => Iff.rfl) (fun _ => rfl)
  obtain ⟨_, _, hcase⟩ := transports_zero_support tr z hz
  have label := R.label_and_lt (P := P) hs₀ hd
  have freshAfter : ∀ h' : hs.QueryCache,
      FreshFrom R (R.label (pre ++ [.and])) ((h', a.2.2) : World hs C) := by
    intro h' x hx win
    rw [label]
    rcases grow.2 x hx with h | h
    · have := fresh x h win
      omega
    · omega
  have liveDraws : cs.failed = false → ∀ k, ∃ x rz, c.1.2 k = some x ∧ a.1 k = some rz := by
    intro hf k
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((good hf).1.1 k (honest k))
    obtain ⟨rz, hrz, -⟩ := (draws k).2 x hx (honest k)
    exact ⟨x, rz, hx, hrz⟩
  have midsOf : cs.failed = false → ∀ sent1 k, ∃ x rz, c.1.2 k = some x ∧ a.1 k = some rz ∧
      andMids real K R.D c.1.2 a.1 sent1 k =
        some (rz, andInbox1 real K R.D c.1.2 a.1 sent1 k) := by
    intro hf sent1 k
    choose x rz hx hr using liveDraws hf
    refine ⟨x k, rz k, hx k, hr k, andMids_of real K (honest k) (hr k)
      (List.any_eq_false.2 fun l _ => ?_)⟩
    rw [andInbox1_honest (honest l) (hx l) (hr l), andOut1_isAbort]
    simp
  rcases hcase with ⟨dead, rfl, -⟩ | ⟨state1, sent1, h1, hle1, ⟨dead, rfl, -⟩ |
    ⟨state2, sent2, h2, hle2, rfl, -⟩⟩
  · refine andStep_complete real K R empty hs₀ hst hd .collector c sched cs hcs good _ a.2 grow.1
      (freshAfter a.2.1) (fun _ _ h => by cases h) (fun hf => ?_) c.1.1
    obtain ⟨i₀, hi₀⟩ := exists_honest R.D
    obtain ⟨x, rz, _, hrz⟩ := liveDraws hf i₀
    rw [dead i₀ hi₀] at hrz
    cases hrz
  · refine andStep_complete real K R empty hs₀ hst hd .collector c sched cs hcs good
      (fun _ => none) (h1, a.2.2) (grow.1.trans ⟨hle1, le_rfl⟩) (freshAfter h1) (fun _ _ h => by cases h) (fun hf => ?_) state1
    obtain ⟨i₀, hi₀⟩ := exists_honest R.D
    obtain ⟨_, _, _, _, hm⟩ := midsOf hf sent1 i₀
    exact absurd (hm.symm.trans (dead i₀ hi₀)) (Option.some_ne_none _)
  have hw : c.2 ≤ ((h2, a.2.2) : World hs C) := grow.1.trans ⟨hle1.trans hle2, le_rfl⟩
  refine andStep_complete real K R empty hs₀ hst hd .collector c sched cs hcs good
    (andNew real K R.D c.1.2 a.1 sent1 sent2) _ hw (freshAfter h2) (fun j a' h => ?_)
    (fun hf => ?_) state2
  · obtain ⟨_, x, m, hx, _, _, rfl⟩ := andNew_some h
    exact ⟨x, _, hx, rfl⟩
  obtain ⟨clean, -⟩ := good hf
  choose x rz hx hr using liveDraws hf
  have mids : ∀ k, andMids real K R.D c.1.2 a.1 sent1 k =
      some (rz k, andInbox1 real K R.D c.1.2 a.1 sent1 k) := fun k => by
    obtain ⟨y, r, hy, hr', hm⟩ := midsOf hf sent1 k
    obtain rfl := Option.some.inj ((hr k).symm.trans hr')
    exact hm
  have cached : ∀ k r, a.1 k = some r →
      DrawsCached R.D R.dealing.seed R.dealing.pair (R.label pre) G.length k r a.2 := by
    intro k r hrk
    obtain ⟨r', h1, h2⟩ := (draws k).2 (x k) (hx k) (honest k)
    rw [hrk] at h1
    obtain rfl := Option.some.inj h1
    exact h2
  have newOf : ∀ j x' rz', c.1.2 j = some x' → a.1 j = some rz' →
      andNew real K R.D c.1.2 a.1 sent1 sent2 j = some (andState (hiddenHash real R.D) K
        .collector x' (andZ K x' rz' (andInbox1 real K R.D c.1.2 a.1 sent1 j)
          (andInbox2 real K R.D c.1.2 a.1 sent1 sent2 j))) := by
    intro j x' rz' hx' hr'
    obtain rfl := Option.some.inj ((hr j).symm.trans hr')
    have ab : (C.parties.any fun l =>
        Msg.isAbort (andInbox2 real K R.D c.1.2 a.1 sent1 sent2 j l)) = false :=
      List.any_eq_false.2 fun l _ => by
        rw [andInbox2_honest (honest l) (hx l) (mids l), andOut2_isAbort]
        simp
    have h := andNew_of (honest j) hx' (mids j) ab
    exact h
  have selfOf : ∀ k y, c.1.2 k = some y → y.ctx.self = k ∧ andGates y = G ∧
      y.tuples.length = s₀.tupleCounts.length := fun k y hy => by
    refine ⟨by rw [(sched k y hy).1]; rfl, (sched k y hy).andGates, ?_⟩
    have := congrArg List.length (sched k y hy).2.2.2.2.1
    simpa using this
  refine andNew_clean_forward real K R.D honest .collector c.1.2 _ s₀.tupleCounts.length
    (fun j => andZ K (x j) (rz j) (andInbox1 real K R.D c.1.2 a.1 sent1 j)
      (andInbox2 real K R.D c.1.2 a.1 sent1 sent2 j))
    (fun j y hy => by
      obtain rfl := Option.some.inj ((hx j).symm.trans hy)
      exact newOf j _ _ (hx j) (hr j))
    (fun j y hy => ⟨(selfOf j y hy).1, (selfOf j y hy).2.2⟩)
    (fun i j y y' hy hy' => by rw [(selfOf i y hy).2.1, (selfOf j y' hy').2.1]) clean
    (fun i j T hi hj => andZ_same real K R.D c.1.2 a.1 sent1 sent2 R.dealing.seed (R.label pre)
      a.2.2 G (fun k y hy => ⟨(selfOf k y hy).1, (selfOf k y hy).2.1⟩)
      (fun k r _ => by rw [hx k]; rfl) (fun k _ => by rw [mids k]; rfl)
      (fun k r hrk T hT hid g hg => (cached k r hrk).1 T hT hid g hg) i j (x i) (x j) (rz i)
      (rz j) (hx i) (hx j) (hr i) (hr j) T (fun ⟨l, hl, _⟩ => honest l hl) hi hj) fun g => ?_
  by_cases hg : g < G.length
  · exact collector_total real K R.D honest c.1.2 _ a.1 sent1 sent2 R.dealing.seed
      R.dealing.pair (R.label pre) s₀.tupleCounts.length a.2 G selfOf
      (fun k => ⟨x k, rz k, hx k, hr k⟩) cached clean.2.2.1 newOf g hg
  · have count : ∀ k y, c.1.2 k = some y → andCount y ≤ g := fun k y hy => by
      rw [(schedOf k y hy).2.2]
      omega
    rw [total_eq_zero R.D c.1.2 fun j y hy T => andX_ge K (count j y hy) T, zero_mul]
    refine total_eq_zero R.D _ fun j y hy T => ?_
    rw [newOf j _ _ (hx j) (hr j)] at hy
    obtain rfl := Option.some.inj hy
    rw [andState_tuples_at K _ (selfOf j (x j) (hx j)).2.2]
    simp only [Option.map_some, Option.getD_some]
    unfold andZ
    exact ite_eq_left (Or.inr (count j (x j) (hx j)))

/-- The lemma of `and` for completeness, in both reshare modes, with no error. -/
theorem completeStep_and (mode : ReshareMode) :
    CompleteStep real K mode (P := P) .and fun _ => 0 := by
  cases mode
  · exact completeStep_and_peer real K
  · exact completeStep_and_collector real K

end Collector

end ThresholdLeanXmss.Mpc
