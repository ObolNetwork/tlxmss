module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Multiplication.AndAfter

/-!
# The contract of `and` in the peer mode

The pads of the peer reshare, the phase of one round, and the relation after it.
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
  {C : Committee} {E P : Type}

section PeerPads

variable [Field E] [Algebra Bit E] (K : Constants C E) (D : Coalition C)
  (stL stR : C.Party → Option (ExecState C P))

/-- A gate's product offset pads the first hidden term when no peer fills that term. All other
term pads vanish. -/
def peerPadTermOf (T : C.Term) (g : ℕ) : Bit :=
  if lackedTerm D.1 = some T ∧ T ∉ filledTerms K then dvSum K D stL stR g else 0

/-- The target of the sum of the pair pads of operator `i` at gate `g` in the peer mode. -/
def peerPadE (i : C.Party) (g : ℕ) : Bit :=
  match lackedTerm D.1 with
  | some T₀ => dvOf K stL stR i g +
      (if K.owner T₀ = i ∧ T₀ ∉ filledTerms K then dvSum K D stL stR g else 0) +
      (if K.filled i = T₀ then dvSum K D stL stR g else 0)
  | none => 0

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- At each gate, the honest operators' peer reshare targets sum to zero. -/
theorem peerPadE_sum (g : ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i : C.Party => i ∉ D.1), peerPadE K D stL stR i g = 0 := by
  have two : ∀ x : Bit, x + x = 0 := fun x => CharTwo.add_self_eq_zero x
  cases hl : lackedTerm D.1 with
  | none => simp [peerPadE, hl]
  | some T₀ =>
    have lacked : ¬ KnownTo D.1 T₀ := lackedTerm_not_known hl
    simp only [peerPadE, hl]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have own : K.owner T₀ ∈ Finset.univ.filter (fun i : C.Party => i ∉ D.1) := by
      simpa using owner_honest K D lacked
    by_cases hf : T₀ ∈ filledTerms K
    · obtain ⟨k₀, _, hk₀⟩ := Finset.mem_map.1 hf
      have honest : k₀ ∈ Finset.univ.filter (fun i : C.Party => i ∉ D.1) := by
        simpa using fun m => lacked ⟨k₀, m, hk₀ ▸ K.filled_held k₀⟩
      have e1 : ∑ i ∈ Finset.univ.filter (fun i : C.Party => i ∉ D.1),
          (if K.owner T₀ = i ∧ T₀ ∉ filledTerms K then dvSum K D stL stR g else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [hf]
      have e2 : ∑ i ∈ Finset.univ.filter (fun i : C.Party => i ∉ D.1),
          (if K.filled i = T₀ then dvSum K D stL stR g else 0) = dvSum K D stL stR g := by
        rw [Finset.sum_eq_single k₀ (fun j _ hj => ite_eq_right fun e => hj
          (K.filled.injective (e.trans hk₀.symm))) (fun h => absurd honest h), ite_eq_left hk₀]
      rw [e1, e2]
      show dvSum K D stL stR g + 0 + dvSum K D stL stR g = 0
      rw [add_zero]
      exact two _
    · have e1 : ∑ i ∈ Finset.univ.filter (fun i : C.Party => i ∉ D.1),
          (if K.owner T₀ = i ∧ T₀ ∉ filledTerms K then dvSum K D stL stR g else 0) =
          dvSum K D stL stR g := by
        rw [Finset.sum_eq_single (K.owner T₀) (fun j _ hj => ite_eq_right fun e => hj e.1.symm)
          (fun h => absurd own h), ite_eq_left ⟨rfl, hf⟩]
      have e2 : ∑ i ∈ Finset.univ.filter (fun i : C.Party => i ∉ D.1),
          (if K.filled i = T₀ then dvSum K D stL stR g else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => ite_eq_right fun e => hf (by
          rw [← e]; exact Finset.mem_map_of_mem _ (Finset.mem_univ i))
      rw [e1, e2, add_zero]
      exact two _

/-- The pads of the pair streams at gate `g` in the peer mode. -/
def peerPadPairOf (g : ℕ) : C.Party → C.Party → Bit :=
  Classical.choose (exists_pad (fun x : Bit => CharTwo.add_self_eq_zero x)
    (Finset.univ.filter (fun i : C.Party => i ∉ D.1)) (fun i => peerPadE K D stL stR i g)
    (peerPadE_sum K D stL stR g))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem peerPadPairOf_symm (g : ℕ) (i j : C.Party) :
    peerPadPairOf K D stL stR g i j = peerPadPairOf K D stL stR g j i :=
  (Classical.choose_spec (exists_pad (fun x : Bit => CharTwo.add_self_eq_zero x)
    (Finset.univ.filter (fun i : C.Party => i ∉ D.1)) (fun i => peerPadE K D stL stR i g)
    (peerPadE_sum K D stL stR g))).1 i j

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem peerPadPairOf_sum (g : ℕ) (i : C.Party) (hi : i ∉ D.1) :
    ∑ j ∈ (Finset.univ.filter (fun j : C.Party => j ∉ D.1)).erase i,
      peerPadPairOf K D stL stR g i j = peerPadE K D stL stR i g :=
  (Classical.choose_spec (exists_pad (fun x : Bit => CharTwo.add_self_eq_zero x)
    (Finset.univ.filter (fun i : C.Party => i ∉ D.1)) (fun i => peerPadE K D stL stR i g)
    (peerPadE_sum K D stL stR g))).2 i (by simpa using hi)

/-- The pads of the phase of `and` in the peer mode, for each name of a key. -/
def peerPad : KeyName C → ℕ → Bit
  | .term T, g => peerPadTermOf K D stL stR T g
  | .pair p, g => peerPadPairOf K D stL stR g p.1.1 p.1.2
  | .parameter, _ => 0

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem padPair_peerPad (i : C.Party) (hi : i ∉ D.1) (count g : ℕ) (hg : g < count)
    (j : C.Party) (hj : j ≠ i) :
    padPair D (peerPad K D stL stR) i count j g =
      if j ∉ D.1 then peerPadPairOf K D stL stR g i j else 0 := by
  unfold padPair
  rw [dite_eq_right hj]
  unfold Committee.pairOf
  by_cases hij : i < j
  · simp [hij, hg, Hidden, peerPad, hi]
  · simp [hij, hg, Hidden, peerPad, hi, peerPadPairOf_symm K D stL stR g j i]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Within the gate count, the peer pad contributes the product offset only to holders of the
first hidden, unfilled term. -/
theorem padTerm_peerPad (i : C.Party) (count g : ℕ) (T : C.Term) :
    padTerm D (peerPad K D stL stR) i count T g =
      if i ∈ C.holders T ∧ g < count then
        (if lackedTerm D.1 = some T ∧ T ∉ filledTerms K then dvSum K D stL stR g else 0)
      else 0 := by
  unfold padTerm
  by_cases h : i ∈ C.holders T ∧ g < count
  · rw [ite_eq_left h]
    by_cases hk : KnownTo D.1 T
    · have : ¬ (lackedTerm D.1 = some T) := fun e => lackedTerm_not_known e hk
      simp [h, Hidden, hk, this]
    · simp [h, Hidden, hk, peerPad, peerPadTermOf]
  · rw [ite_eq_right h, ite_eq_right (fun h' : i ∈ C.holders T ∧ g < count ∧ Hidden D (.term T) =>
      h ⟨h'.1, h'.2.1⟩)]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- With the pads of the peer mode, the value `u_i` of an honest operator differs in the two runs
by `dvSum` when it fills the first lacked term, and it is the same else. -/
theorem peerU_add (i : C.Party) (hi : i ∉ D.1) (a b : ExecState C P) (ha : stL i = some a)
    (hb : stR i = some b) (sa : a.ctx.self = i) (sb : b.ctx.self = i) (count : ℕ)
    (rzL rzR : PrssOutput C Bit) (rel : DrawRel D (peerPad K D stL stR) count i rzL rzR)
    (g : ℕ) (hg : g < count) (hnone : lackedTerm D.1 = none → andV K a g = andV K b g) :
    peerU K a rzL g = peerU K b rzR g +
      if lackedTerm D.1 = some (K.filled i) then dvSum K D stL stR g else 0 := by
  have two : ∀ x : Bit, x + x = 0 := fun x => CharTwo.add_self_eq_zero x
  have hdv : dvOf K stL stR i g = andV K a g + andV K b g := by simp [dvOf, ha, hb]
  have hB : ∑ j ∈ Finset.univ.erase i, rzL.2 j g =
      ∑ j ∈ Finset.univ.erase i, rzR.2 j g + peerPadE K D stL stR i g := by
    rw [← peerPadPairOf_sum K D stL stR g i hi]
    have pads : ∑ j ∈ Finset.univ.erase i, padPair D (peerPad K D stL stR) i count j g =
        ∑ j ∈ (Finset.univ.filter (fun j : C.Party => j ∉ D.1)).erase i,
          peerPadPairOf K D stL stR g i j := by
      have e : (Finset.univ.filter (fun j : C.Party => j ∉ D.1)).erase i =
          (Finset.univ.erase i).filter (fun j : C.Party => j ∉ D.1) := by
        ext j
        simp [and_comm]
      rw [e, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j hj => ?_
      exact padPair_peerPad K D stL stR i hi count g hg j (Finset.ne_of_mem_erase hj)
    rw [← pads, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => rel.2 j g
  have hC : ∑ T ∈ Finset.univ.filter (fun T : C.Term => T ∉ filledTerms K ∧ K.owner T = i),
        rzL.1 T g =
      ∑ T ∈ Finset.univ.filter (fun T : C.Term => T ∉ filledTerms K ∧ K.owner T = i),
        rzR.1 T g +
      ∑ T ∈ Finset.univ.filter (fun T : C.Term => T ∉ filledTerms K ∧ K.owner T = i),
        (if lackedTerm D.1 = some T then dvSum K D stL stR g else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T hT => ?_
    obtain ⟨nf, own⟩ := (Finset.mem_filter.1 hT).2
    have held : i ∈ C.holders T := own ▸ K.owner_held T
    rw [rel.1 T g, padTerm_peerPad K D stL stR i count g T]
    simp [held, hg, nf]
  have hD : ∑ T ∈ Finset.univ.filter (fun T : C.Term => T ∉ filledTerms K ∧ K.owner T = i),
        (if lackedTerm D.1 = some T then dvSum K D stL stR g else 0) =
      match lackedTerm D.1 with
      | some T₀ => if K.owner T₀ = i ∧ T₀ ∉ filledTerms K then dvSum K D stL stR g else 0
      | none => 0 := by
    cases hl : lackedTerm D.1 with
    | none => simp
    | some T₀ =>
      simp only [Option.some.injEq]
      rw [Finset.sum_ite_eq]
      by_cases h : K.owner T₀ = i ∧ T₀ ∉ filledTerms K
      · simp [h]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [ite_eq_right (fun h' => h ⟨h'.2, h'.1⟩), ite_eq_right h]
  unfold peerU
  rw [sa, sb, hB, hC, hD]
  cases hl : lackedTerm D.1 with
  | none =>
    simp only [peerPadE, hl, add_zero, reduceCtorEq, ite_false]
    rw [hnone hl]
  | some T₀ =>
    simp only [peerPadE, hl, hdv, Option.some.injEq]
    by_cases ho : K.owner T₀ = i ∧ T₀ ∉ filledTerms K
    · rw [ite_eq_left ho]
      by_cases hf : T₀ = K.filled i
      · rw [ite_eq_left hf.symm, ite_eq_left hf]
        linear_combination two (andV K a g) + two (dvSum K D stL stR g)
      · rw [ite_eq_right (fun e => hf e.symm), ite_eq_right hf]
        linear_combination two (andV K a g) + two (dvSum K D stL stR g)
    · rw [ite_eq_right ho]
      by_cases hf : T₀ = K.filled i
      · rw [ite_eq_left hf.symm, ite_eq_left hf]
        linear_combination two (andV K a g)
      · rw [ite_eq_right (fun e => hf e.symm), ite_eq_right hf]
        linear_combination two (andV K a g)

end PeerPads

section PeerRound

variable [Field E] [Algebra Bit E] (real : Hash C (OracleComp (unifSpec + hs)))
  (K : Constants C E) (D : Coalition C)

/-- The last step of `and` in the peer mode at one operator. -/
def peerPost (s : ExecState C P) (rz : PrssOutput C Bit) (inbox : Mail C E) :
    Option (ExecState C P) :=
  some (andState (hiddenHash real D) K .peer s (peerZ (hiddenHash real D) K s rz inbox))

/-- The inbox of operator `j` in the round of `and` in the peer mode. -/
def peerInbox (st : C.Party → Option (ExecState C P)) (rs : C.Party → Option (PrssOutput C Bit))
    (sent : C.Party → C.Party → Option (Msg E)) (j : C.Party) : Mail C E :=
  roundInbox D sent (fun k => roundStep
    ((cutRound (andLoc (E := E) real D) (peerOut (hiddenHash real D) K)
      (fun s r inbox => pure (peerPost real K D s r inbox)) st).2.1 k)
    ((cutRound (andLoc (E := E) real D) (peerOut (hiddenHash real D) K)
      (fun s r inbox => pure (peerPost real K D s r inbox)) st).2.2 k)
    (rs k)) j

/-- The new states after the round of `and` in the peer mode. -/
def peerNew (st : C.Party → Option (ExecState C P)) (rs : C.Party → Option (PrssOutput C Bit))
    (sent : C.Party → C.Party → Option (Msg E)) : C.Party → Option (ExecState C P) :=
  roundState D (andLoc (E := E) real D) (peerOut (hiddenHash real D) K) (peerPost real K D) st rs
    sent

variable {real K D}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The receiver gets the adversary's chosen message from a corrupt sender. -/
theorem peerInbox_corrupt {st : C.Party → Option (ExecState C P)}
    {rs : C.Party → Option (PrssOutput C Bit)} {sent : C.Party → C.Party → Option (Msg E)}
    {j k : C.Party} (hk : k ∈ D.1) : peerInbox real K D st rs sent j k = sent k j := by
  simp [peerInbox, roundInbox, hk]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The receiver gets the peer reshare message from a live honest sender with draws. -/
theorem peerInbox_honest {st : C.Party → Option (ExecState C P)}
    {rs : C.Party → Option (PrssOutput C Bit)} {sent : C.Party → C.Party → Option (Msg E)}
    {j k : C.Party} {x : ExecState C P} {rz : PrssOutput C Bit} (hk : k ∉ D.1)
    (hx : st k = some x) (hr : rs k = some rz) :
    peerInbox real K D st rs sent j k = peerOut (hiddenHash real D) K x rz j := by
  simp [peerInbox, roundInbox, hk, hr, roundStep, Step.delivered, cutRound, hx]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- An honest sender with no draws sends an abort to each receiver. -/
theorem peerInbox_abort {st : C.Party → Option (ExecState C P)}
    {rs : C.Party → Option (PrssOutput C Bit)} {sent : C.Party → C.Party → Option (Msg E)}
    {j k : C.Party} (hk : k ∉ D.1) (hr : rs k = none) :
    peerInbox real K D st rs sent j k = some .abort := by
  simp [peerInbox, roundInbox, hk, hr, roundStep, Step.delivered]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- An ordinary peer reshare message contains no abort. -/
theorem peerOut_isAbort (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C)))
    (x : ExecState C P) (rz : PrssOutput C Bit) (j : C.Party) :
    Msg.isAbort (peerOut (E := E) hash K x rz j) = false := by
  unfold peerOut
  split_ifs
  · simp [bitCodec, Msg.isAbort]
  · rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A surviving peer had a live honest state, draws and an inbox without an abort, and applied
the AND state update. -/
theorem peerNew_some {st : C.Party → Option (ExecState C P)}
    {rs : C.Party → Option (PrssOutput C Bit)} {sent : C.Party → C.Party → Option (Msg E)}
    {j : C.Party} {a' : ExecState C P} (h : peerNew real K D st rs sent j = some a') :
    j ∉ D.1 ∧ ∃ x rz, st j = some x ∧ rs j = some rz ∧
      (C.parties.any fun k => Msg.isAbort (peerInbox real K D st rs sent j k)) = false ∧
      a' = andState (hiddenHash real D) K .peer x
        (peerZ (hiddenHash real D) K x rz (peerInbox real K D st rs sent j)) := by
  unfold peerNew roundState at h
  cases hr : rs j with
  | none => simp [hr] at h
  | some rz =>
    cases hx : st j with
    | none => simp [hr, hx] at h
    | some x =>
      simp only [hr, hx] at h
      split_ifs at h with hj ab
      first
        | (cases h; done)
        | exact ⟨hj, x, rz, rfl, rfl, Bool.eq_false_iff.2 ab, (Option.some.inj h).symm⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- If any peer survives the round, all honest operators had draws. -/
theorem peerNew_full {st : C.Party → Option (ExecState C P)}
    {rs : C.Party → Option (PrssOutput C Bit)} {sent : C.Party → C.Party → Option (Msg E)}
    {j : C.Party} {a' : ExecState C P} (h : peerNew real K D st rs sent j = some a') :
    ∀ k, k ∉ D.1 → (rs k).isSome := by
  intro k hk
  obtain ⟨_, _, _, _, _, ab, _⟩ := peerNew_some h
  by_contra hn
  have hnone : rs k = none := Option.not_isSome_iff_eq_none.1 hn
  have : (C.parties.any fun k => Msg.isAbort (peerInbox real K D st rs sent j k)) = true :=
    List.any_eq_true.2 ⟨k, by simp [Committee.parties], by rw [peerInbox_abort hk hnone]; rfl⟩
  rw [this] at ab
  cases ab

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A live honest peer with draws installs its product sharing when its inbox has no abort. -/
theorem peerNew_of {st : C.Party → Option (ExecState C P)}
    {rs : C.Party → Option (PrssOutput C Bit)} {sent : C.Party → C.Party → Option (Msg E)}
    {j : C.Party} {x : ExecState C P} {rz : PrssOutput C Bit} (hj : j ∉ D.1) (hx : st j = some x)
    (hr : rs j = some rz)
    (ab : (C.parties.any fun k => Msg.isAbort (peerInbox real K D st rs sent j k)) = false) :
    peerNew real K D st rs sent j = some (andState (hiddenHash real D) K .peer x
      (peerZ (hiddenHash real D) K x rz (peerInbox real K D st rs sent j))) := by
  unfold peerNew roundState
  simp only [hr, hx]
  split_ifs
  all_goals first
    | rfl

    | exact absurd ‹_ = true› (Bool.eq_false_iff.1 ab)

omit [Field E] [Algebra Bit E] in
/-- A phase of one round for a step that is a program of one round at each state of the cut. -/
theorem phase_oneRound_on (D : Coalition C) (net : NetAdversary (StreamWorld hs C) C E)
    (fuel : ℕ) {ρ : Type} (x : ExecM (StreamWorld hs C) C E P Unit)
    (loc : ExecState C P → OracleComp (unifSpec + StreamWorld hs C) ρ)
    (out : ExecState C P → ρ → Mail C E)
    (post : ExecState C P → ρ → Mail C E →
      OracleComp (unifSpec + StreamWorld hs C) (Option (ExecState C P)))
    (c : Cut C P (World hs C) net.State)
    (hx : ∀ i s, c.1.2 i = some s → x.runFrom s = oneRound (loc s) (out s) (post s)) :
    phase worldRoles D net (fuel + 1) x c = (roundForm D net loc out post c.1.1 c.1.2).run c.2 := by
  unfold roundForm roundRest
  unfold phase
  refine Eq.trans (congrArg
    (fun p => (executePhase worldRoles D net (fuel + 1) c.1.1 p).run c.2)
    (funext fun i => ?_ : _ = roundProgram (cutRound loc out post c.1.2).1
      (cutRound loc out post c.1.2).2.1 (cutRound loc out post c.1.2).2.2)) ?_
  · cases h : c.1.2 i with
    | none => simp [roundProgram, cutRound, h]
    | some s => simp [roundProgram, cutRound, h, hx i s h]
  · rw [executePhase_oneRound worldRoles (fun b => by simp [worldRoles])
      (fun x f => by simp [worldRoles])]

end PeerRound

section PeerContract

variable [Field E] [Algebra Bit E] (real : Hash C (OracleComp (unifSpec + hs)))
  (K : Constants C E)

/-- With the pads of the peer mode, the messages to the coalition are equal in the two runs. -/
private theorem peer_messages (R : Run C P) {σ : Type} {pre : Program P} {s : Sym}
    {cL cR : Cut C P (World hs C) σ} (rel : Related real R pre s cL cR)
    (a b : (C.Party → Option (PrssOutput C Bit)) × World hs C)
    (hab : DrawsMid R (peerPad K R.D cL.1.2 cR.1.2) (R.label pre)
      (layerGates s.circuits s.layers).length cL cR a b) :
    roundMessages R.D (andLoc (E := E) real R.D) (peerOut (hiddenHash real R.D) K)
        (fun s r inbox => pure (peerPost real K R.D s r inbox)) cL.1.2 a.1 =
      roundMessages R.D (andLoc (E := E) real R.D) (peerOut (hiddenHash real R.D) K)
        (fun s r inbox => pure (peerPost real K R.D s r inbox)) cR.1.2 b.1 := by
  funext c' i
  unfold roundMessages
  by_cases h : c' ∈ R.D.1 ∧ i ∉ R.D.1
  · simp only [h, ]
    obtain ⟨hnoneL, hnoneR, hrel⟩ := hab.1 i
    cases hL : a.1 i with
    | none =>
      rw [hnoneR.2 hL]
      rfl
    | some rzL =>
      cases hR : b.1 i with
      | none => rw [hnoneR.1 hR] at hL; cases hL
      | some rzR =>
        obtain ⟨xa, xb, _, ha, hb, _, _⟩ := and_stOf real R rel hab hL
        have st := rel.andStates real R ha hb
        show (cutRound _ _ _ cL.1.2).2.1 i rzL c' = (cutRound _ _ _ cR.1.2).2.1 i rzR c'
        rw [cutRound_out _ _ _ ha, cutRound_out _ _ _ hb]
        unfold peerOut
        rw [st.selfL, st.selfR, st.countL, st.countR]
        by_cases send : c' ≠ i ∧ c' ∈ C.holders (K.filled i)
        · rw [ite_eq_left send, ite_eq_left send]
          have known : KnownTo R.D.1 (K.filled i) := ⟨c', h.1, send.2⟩
          have ne : lackedTerm R.D.1 ≠ some (K.filled i) := fun e => lackedTerm_not_known e known
          congr 2
          unfold vector
          refine List.map_congr_left fun g hg => ?_
          rw [peerU_add K R.D cL.1.2 cR.1.2 i h.2 xa xb ha hb st.selfL st.selfR _ rzL rzR
            (hrel rzL rzR hL hR) g (List.mem_range.1 hg) (fun hl => congrFun (andV_congr K
              (st.selfL.trans st.selfR.symm) st.gates fun T _ =>
                (st.known T (known_of_none hl T)).1) g), ite_eq_right ne, add_zero]
        · rw [ite_eq_right send, ite_eq_right send]
  · simp only [h, ite_false]

/-- The relation `Mid` after the PRSS draws of `and` in the peer mode. -/
def PeerMid (R : Run C P) (pre : Program P) (s : Sym) {σ : Type}
    (cL cR : Cut C P (World hs C) σ)
    (a b : (C.Party → Option (PrssOutput C Bit)) × World hs C) : Prop :=
  DrawsMid R (peerPad K R.D cL.1.2 cR.1.2) (R.label pre) (layerGates s.circuits s.layers).length
      cL cR a b ∧
    (∀ i rz, a.1 i = some rz → ∀ T, i ∈ C.holders T → Hidden R.D (.term T) →
      ∀ g < (layerGates s.circuits s.layers).length,
        a.2.2 (cell (.term T) (R.dealing.seed T) (R.label pre) g) = some (rz.1 T g)) ∧
    (∀ i rz, b.1 i = some rz → ∀ T, i ∈ C.holders T → Hidden R.D (.term T) →
      ∀ g < (layerGates s.circuits s.layers).length,
        b.2.2 (cell (.term T) (R.emuSeeds T) (R.label pre) g) = some (rz.1 T g))

/-- The relation after the round of `and` in the peer mode. -/
def PeerAfter (P : Type) : Prop :=
  ∀ (R : Run C P) {σ : Type} {pre : Program P} {s : Sym} {cL cR : Cut C P (World hs C) σ},
    pre.symFrom Sym.start = some s → (s.stage = .inputs ∨ s.stage = .layers) →
    s.layers < depth s.circuits → Related real R pre s cL cR →
    ∀ a b, PeerMid K R pre s cL cR a b → HoldersAgree (layerGates s.circuits s.layers).length a.1 →
      HoldersAgree (layerGates s.circuits s.layers).length b.1 →
      ∀ (state' : σ) sent (h' : hs.QueryCache),
      a.2.1 ≤ h' →
      Related real R (pre ++ [.and]) { s with stage := .layers, layers := s.layers + 1 }
        ((state', peerNew real K R.D cL.1.2 a.1 sent), (h', a.2.2))
        ((state', peerNew real K R.D cR.1.2 b.1 sent), (h', b.2.2))

/-- The contract of `and` in the peer mode, from the relation after the round. -/
theorem andContract_peer_of [Fintype E] (streams : StreamsSettle hs C real)
    (after : PeerAfter real K P) :
    AndContract real K .peer P := by
  intro R proper s s' pre next path hsym net admits
  obtain ⟨net₀, rfl⟩ := admits
  intro (cL : Cut C P (World hs C) net₀.State) (cR : Cut C P (World hs C) net₀.State) h fuel
    hfuel
  obtain ⟨s₀, hs₀, rel⟩ := h
  obtain rfl : s₀ = s := Option.some.inj (hs₀.symm.trans hsym)
  have hn : (s₀.stage = .inputs ∨ s₀.stage = .layers) ∧
      ({ s₀ with stage := Stage.layers, layers := s₀.layers + 1 } : Sym) = s' := by
    simpa [Instr.next] using next
  obtain ⟨hst, rfl⟩ := hn
  show Transports 0 (R.Rel real net₀.State (pre ++ [.and]))
    (phase worldRoles R.D (liftNet net₀) fuel
      (Program.exec (hiddenHash real R.D) K .peer none [.and]) cL)
    (phase worldRoles R.D (liftNet net₀) fuel
      (Program.exec (hiddenHash real R.D) K .peer (some ⟨R.D, R.shifts⟩) [.and]) cR)
  by_cases hd : s₀.layers < depth s₀.circuits
  · have one : 1 ≤ fuel := by
      have h := hfuel
      have lt : s₀.layers < s₀.depth := lt_of_lt_of_le hd (depth_circuits_le s₀)
      simp only [Program.rounds, Program.sumFrom, Instr.rounds, next, lt, ite_true] at h
      simpa [ReshareMode.rounds] using h
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    have window := R.window_of_path proper hs₀ path
    have layOf : ∀ (c : Cut C P (World hs C) net₀.State) (ctx : C.Party → Context C),
        (∀ i a, c.1.2 i = some a → Scheduled s₀ (R.label pre) (ctx i) a) →
        ∀ i a, c.1.2 i = some a → a.layer < depth a.circuits := by
      intro c ctx sched i a ha
      rw [(sched i a ha).circuits, (sched i a ha).2.2.2.1]
      exact hd
    have schedL : ∀ i x, cL.1.2 i = some x →
        x.ctx = contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i) ∧
          x.run.label = R.label pre ∧
          andCount x = (layerGates s₀.circuits s₀.layers).length := fun i x hx =>
      ⟨(rel.scheduleL i x hx).1, (rel.scheduleL i x hx).2.2.2.2.2.2.2.1,
        (rel.scheduleL i x hx).andCount⟩
    have schedR : ∀ i x, cR.1.2 i = some x →
        x.ctx = contextOf i (keysOn R.param R.emuSeeds R.emuPairs i) ∧
          x.run.label = R.label pre ∧
          andCount x = (layerGates s₀.circuits s₀.layers).length := fun i x hx =>
      ⟨(rel.scheduleR i x hx).1, (rel.scheduleR i x hx).2.2.2.2.2.2.2.1,
        (rel.scheduleR i x hx).andCount⟩
    rw [phase_oneRound_on R.D (liftNet net₀) k _ (andLoc (E := E) real R.D)
        (peerOut (hiddenHash real R.D) K) (fun s r inbox => pure (peerPost real K R.D s r inbox)) cL
        (fun i x hx => exec_and_peer (hiddenHash real R.D) K none x
          (layOf cL _ rel.scheduleL i x hx)),
      phase_oneRound_on R.D (liftNet net₀) k _ (andLoc (E := E) real R.D)
        (peerOut (hiddenHash real R.D) K) (fun s r inbox => pure (peerPost real K R.D s r inbox)) cR
        (fun i x hx => exec_and_peer (hiddenHash real R.D) K (some ⟨R.D, R.shifts⟩) x
          (layOf cR _ rel.scheduleR i x hx))]
    unfold roundForm
    rw [← rel.adversary]
    have draws : Transports 0 (fun a b => PeerMid K R pre s₀ cL cR a b ∧
        HoldersAgree (layerGates s₀.circuits s₀.layers).length a.1 ∧
        HoldersAgree (layerGates s₀.circuits s₀.layers).length b.1)
        ((OverPermutation.sequenceFin (roundLocal worldRoles R.D
          (cutRound (andLoc (E := E) real R.D) (peerOut (hiddenHash real R.D) K)
            (fun s r inbox => pure (peerPost real K R.D s r inbox)) cL.1.2).1)).run cL.2)
        ((OverPermutation.sequenceFin (roundLocal worldRoles R.D
          (cutRound (andLoc (E := E) real R.D) (peerOut (hiddenHash real R.D) K)
            (fun s r inbox => pure (peerPost real K R.D s r inbox)) cR.1.2).1)).run cR.2) :=
      transports_support (transports_support (andLocals_transports real K R rel window _) _ _
        (fun z hz => (andLocals_record real K R.D R.dealing.seed R.dealing.pair (R.label pre)
          _ cL.1.2 schedL cL.2 z hz).1)
        (fun z hz => (andLocals_record real K R.D R.emuSeeds R.emuPairs (R.label pre)
          _ cR.1.2 schedR cR.2 z hz).1)) _ _
        (fun z hz => andLocals_agree real streams K R.D R.dealing.seed R.dealing.pair (R.label pre)
          _ cL.1.2 schedL cL.2 z hz)
        (fun z hz => andLocals_agree real streams K R.D R.emuSeeds R.emuPairs (R.label pre)
          _ cR.1.2 schedR cR.2 z hz)
    have h := transports_bind_run (ε' := 0) (S := R.Rel real net₀.State (pre ++ [.and])) draws
        fun a b hab => by
      have base := roundRest_transports R.D net₀ (andLoc (E := E) real R.D)
        (peerOut (hiddenHash real R.D) K) (peerPost real K R.D)
        cL.1.1 cL.1.2 cR.1.2 a.1 b.1 a.2 b.2
        ⟨fun h i hi => (hab.1.1.1 i).2.1.2 (h i hi), fun h i hi => (hab.1.1.1 i).2.1.1 (h i hi)⟩
        (peer_messages real K R rel a b hab.1.1) hab.1.1.2.hash
      refine ThresholdLeanXmss.Mpc.transports_mono (R' := R.Rel real net₀.State (pre ++ [.and]))
        le_rfl ?_ base
      rintro x y (⟨_, rfl, rfl⟩ | ⟨state', sent, h', hle, rfl, rfl⟩)
      · exact ⟨_, symFrom_append_single hs₀ next,
          rel.andDead real R hs₀ hd cL.1.1 a.2 b.2 hab.1.1.2.hash hab.1.1.2.leL hab.1.1.2.leR
            hab.1.1.2.newL hab.1.1.2.newR⟩
      · exact ⟨_, symFrom_append_single hs₀ next,
          after R hs₀ hst hd rel a b hab.1 hab.2.1 hab.2.2 state' sent h' hle⟩
    rw [zero_add] at h
    exact h
  · exact and_skip real K .peer R hs₀ hst hd (liftNet net₀) fuel cL cR rel

end PeerContract

end ThresholdLeanXmss.Mpc
