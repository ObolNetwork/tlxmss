module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.CheckInv
public import ThresholdLeanXmssDkg.Proofs.Mpc.HonestExecution.Complete

/-!
# Liveness in a phase of one round

An honest operator with no state sends the abort frame in the round, and each honest operator that
gets it aborts.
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
  {C : Committee} {E : Type} {P : Type}

section Live

variable (D : Coalition C) (net : NetAdversary (StreamWorld hs C) C E)

/-- The local steps of an honest operator with no state give no result. -/
private theorem roundLocals_none {ρ₀ ρ α : Type} (loc : ρ₀ → OracleComp (unifSpec + StreamWorld hs C) ρ)
    (out : ρ₀ → ρ → Mail C E)
    (post : ρ₀ → ρ → Mail C E → OracleComp (unifSpec + StreamWorld hs C) (Option α))
    (st : C.Party → Option ρ₀) (w : World hs C) (y : (C.Party → Option ρ) × World hs C)
    (hy : y ∈ support ((OverPermutation.sequenceFin
      (roundLocal worldRoles D (cutRound loc out post st).1)).run w)) :
    ∀ k, (st k = none → y.1 k = none) ∧ (k ∉ D.1 → st k ≠ none → y.1 k ≠ none) := by
  refine (support_sequenceFin (fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun k (a : Option ρ) _ => (st k = none → a = none) ∧ (k ∉ D.1 → st k ≠ none → a ≠ none))
    (fun _ _ _ _ h _ => h) _ ?_ w y hy).2
  intro k w' z hz
  refine ⟨trivial, ?_⟩
  unfold roundLocal cutRound at hz
  by_cases hk : k ∈ D.1
  · simp only [hk, ite_true, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨fun _ => rfl, fun h => absurd hk h⟩
  · cases hs : st k with
    | none =>
      simp only [hk, ite_false, hs, Option.map_none, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨fun _ => rfl, fun _ h => absurd rfl h⟩
    | some e =>
      simp only [hk, ite_false, hs, Option.map_some, StateT.run_map, support_map,
        Set.mem_image] at hz
      obtain ⟨r, _, rfl⟩ := hz
      exact ⟨fun h => by simp at h, fun _ _ => by simp⟩

/-- In the rest of a round, an honest operator with no result makes each operator abort. -/
private theorem roundRest_dead {ρ₀ ρ α : Type} (loc : ρ₀ → OracleComp (unifSpec + StreamWorld hs C) ρ)
    (out : ρ₀ → ρ → Mail C E)
    (post : ρ₀ → ρ → Mail C E → OracleComp (unifSpec + StreamWorld hs C) (Option α))
    (state : net.State) (st : C.Party → Option ρ₀) (rs : C.Party → Option ρ) {k : C.Party}
    (hk : k ∉ D.1) (dead : rs k = none) (w : World hs C)
    (z : (net.State × (C.Party → Option α)) × World hs C)
    (hz : z ∈ support ((roundRest D net loc out post state st rs).run w)) :
    ∀ j, z.1.2 j = none := by
  unfold roundRest at hz
  split_ifs at hz with hall
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact fun _ => rfl
  · simp only [StateT.run_bind, support_bind, Set.mem_iUnion, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨y, -, os, hos, rfl⟩ := hz
    refine (support_sequenceFin (fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
      (fun _ (a : Option α) _ => a = none) (fun _ _ _ _ h _ => h) _ ?_ y.2 os hos).2
    intro j w' o ho
    refine ⟨trivial, ?_⟩
    have ab : (C.parties.any fun k' => Msg.isAbort (roundInbox D y.1.2 (fun k' =>
        roundStep ((cutRound loc out post st).2.1 k') ((cutRound loc out post st).2.2 k')
          (rs k')) j k')) = true :=
      List.any_eq_true.2 ⟨k, by simp [Committee.parties], by
        simp [roundInbox, hk, dead, roundStep, Step.delivered, Msg.isAbort]⟩
    unfold roundFinish at ho
    cases hr : rs j with
    | none =>
      simp only [hr, StateT.run_pure, support_pure, Set.mem_singleton_iff] at ho
      subst ho
      rfl
    | some r =>
      simp only [hr, ab, ite_true, ite_self, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at ho
      subst ho
      rfl

/-- A phase of one round from a cut where an honest operator has no state ends with no state. -/
private theorem cutPhase_oneRound_dead {ρ₀ ρ α : Type} (fuel : ℕ)
    (prog : ρ₀ → PartyM (StreamWorld hs C) C E RealSpec α)
    (loc : ρ₀ → OracleComp (unifSpec + StreamWorld hs C) ρ) (out : ρ₀ → ρ → Mail C E)
    (post : ρ₀ → ρ → Mail C E → OracleComp (unifSpec + StreamWorld hs C) (Option α))
    (hx : ∀ e, prog e = oneRound (loc e) (out e) (post e))
    (c : (net.State × (C.Party → Option ρ₀)) × World hs C) {k : C.Party} (hk : k ∉ D.1)
    (dead : c.1.2 k = none) :
    ∀ z ∈ support (cutPhase D net (fuel + 1) prog c), ∀ j, z.1.2 j = none := by
  intro z hz
  rw [cutPhase_oneRound D net fuel prog loc out post hx c, StateT.run_bind] at hz
  simp only [support_bind, Set.mem_iUnion] at hz
  obtain ⟨y, hy, hz⟩ := hz
  exact roundRest_dead D net loc out post c.1.1 c.1.2 y.1 hk
    ((roundLocals_none D loc out post c.1.2 c.2 y hy k).1 dead) y.2 z hz

/-- If an honest operator is live after a phase of one round, then each honest operator was live
before it. -/
theorem cutPhase_oneRound_live {ρ₀ ρ α : Type} (fuel : ℕ)
    (prog : ρ₀ → PartyM (StreamWorld hs C) C E RealSpec α)
    (loc : ρ₀ → OracleComp (unifSpec + StreamWorld hs C) ρ) (out : ρ₀ → ρ → Mail C E)
    (post : ρ₀ → ρ → Mail C E → OracleComp (unifSpec + StreamWorld hs C) (Option α))
    (hx : ∀ e, prog e = oneRound (loc e) (out e) (post e))
    (c : (net.State × (C.Party → Option ρ₀)) × World hs C)
    (z : (net.State × (C.Party → Option α)) × World hs C)
    (hz : z ∈ support (cutPhase D net (fuel + 1) prog c)) {j : C.Party} (live : (z.1.2 j).isSome) :
    ∀ k, k ∉ D.1 → (c.1.2 k).isSome := by
  intro k hk
  by_contra dead
  rw [cutPhase_oneRound_dead D net fuel prog loc out post hx c hk
    (Option.not_isSome_iff_eq_none.1 dead) z hz j] at live
  exact Bool.false_ne_true live

/-- A round without a local step returns unit at each live honest operator. -/
def unitResults {ρ₀ : Type} (st : C.Party → Option ρ₀) : C.Party → Option Unit :=
  fun i => if i ∈ D.1 then none else (st i).map fun _ => ()

/-- A phase of one round with no local step is the rest of the round on the unit results. -/
private theorem cutPhase_pureRound {ρ₀ α : Type} (fuel : ℕ)
    (prog : ρ₀ → PartyM (StreamWorld hs C) C E RealSpec α) (out : ρ₀ → Mail C E)
    (g : ρ₀ → Mail C E → Option α)
    (hx : ∀ e, prog e = oneRound (pure ()) (fun _ => out e) fun _ inbox => pure (g e inbox))
    (c : (net.State × (C.Party → Option ρ₀)) × World hs C) :
    cutPhase D net (fuel + 1) prog c =
      (roundRest D net (fun _ => pure ()) (fun e _ => out e) (fun e _ inbox => pure (g e inbox))
        c.1.1 c.1.2 (unitResults D c.1.2)).run c.2 := by
  rw [cutPhase_oneRound D net fuel prog (fun _ => pure ()) (fun e _ => out e)
    (fun e _ inbox => pure (g e inbox)) hx c]
  have locs : OverPermutation.sequenceFin (roundLocal worldRoles D (cutRound
      (fun _ : ρ₀ => (pure () : OracleComp (unifSpec + StreamWorld hs C) Unit)) (fun e _ => out e)
      (fun e _ inbox => pure (g e inbox)) c.1.2).1) = pure (unitResults D c.1.2) := by
    rw [← ThresholdLeanXmss.Dkg.sequenceFin_pure]
    congr 1
    funext i
    unfold roundLocal cutRound unitResults
    by_cases hi : i ∈ D.1
    · simp [hi]
    · cases h : c.1.2 i with
      | none => simp [hi, h]
      | some e =>
        simp only [hi, ite_false, h, Option.map_some]
        show some <$> simulateQ worldImpl (pure ()) = _
        simp
  rw [locs, pure_bind]

/-- The inbox uses the messages of the coalition and includes an abort frame from each honest
operator without a state. -/
def pureInbox {ρ₀ : Type} (out : ρ₀ → Mail C E) (st : C.Party → Option ρ₀)
    (sent : C.Party → C.Party → Option (Msg E)) (j : C.Party) : Mail C E := fun k =>
  if k ∈ D.1 then sent k j else
    match st k with
    | some e => out e j
    | none => some .abort

/-- An operator aborts on an abort frame in a round without a local step. -/
def pureState {ρ₀ α : Type} (out : ρ₀ → Mail C E) (g : ρ₀ → Mail C E → Option α)
    (st : C.Party → Option ρ₀) (sent : C.Party → C.Party → Option (Msg E)) (j : C.Party) :
    Option α :=
  match st j with
  | none => none
  | some e =>
    if j ∈ D.1 then none
    else if C.parties.any fun k => Msg.isAbort (pureInbox D out st sent j k) then none
    else g e (pureInbox D out st sent j)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The new state after a round with no local step. -/
private theorem roundState_pure {ρ₀ α : Type} (out : ρ₀ → Mail C E) (g : ρ₀ → Mail C E → Option α)
    (st : C.Party → Option ρ₀) (sent : C.Party → C.Party → Option (Msg E)) (j : C.Party) :
    roundState D (hs := hs) (fun _ => pure ()) (fun e _ => out e) (fun e _ inbox => g e inbox) st
        (unitResults D st) sent j = pureState D out g st sent j := by
  have inbox : roundInbox D sent (fun k => roundStep ((cutRound (hs := hs) (fun _ : ρ₀ => pure ())
      (fun e _ => out e) (fun e _ inbox => pure (g e inbox)) st).2.1 k)
      ((cutRound (hs := hs) (fun _ : ρ₀ => pure ()) (fun e _ => out e)
        (fun e _ inbox => pure (g e inbox)) st).2.2 k) (unitResults D st k)) j =
      pureInbox D out st sent j := by
    funext k
    unfold roundInbox pureInbox
    by_cases hk : k ∈ D.1
    · simp [hk]
    · cases h : st k <;> simp [hk, h, unitResults, roundStep, Step.delivered, cutRound]
  unfold roundState pureState
  simp only [inbox]
  unfold unitResults
  by_cases hj : j ∈ D.1
  · cases st j <;> simp [hj]
  · cases st j <;> simp [hj]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A new state after a round with no local step comes from a state before it, at an honest
operator, when each honest operator had a state. -/
theorem pureState_some {ρ₀ α : Type} {out : ρ₀ → Mail C E} {g : ρ₀ → Mail C E → Option α}
    {st : C.Party → Option ρ₀} {sent : C.Party → C.Party → Option (Msg E)} {j : C.Party} {a : α}
    (h : pureState D out g st sent j = some a) :
    j ∉ D.1 ∧ (∀ k, k ∉ D.1 → st k ≠ none) ∧ ∃ e, st j = some e ∧
      g e (pureInbox D out st sent j) = some a := by
  unfold pureState at h
  cases hj : st j with
  | none => simp [hj] at h
  | some e =>
    rw [hj] at h
    dsimp only at h
    split_ifs at h with hD ab
    refine ⟨hD, fun k hk hk' => ?_, e, rfl, h⟩
    have : (C.parties.any fun k' => Msg.isAbort (pureInbox D out st sent j k')) = true :=
      List.any_eq_true.2 ⟨k, by simp [Committee.parties], by simp [pureInbox, hk, hk', Msg.isAbort]⟩
    exact ab this

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Two rounds with no local step and one list of messages of the coalition have the same live
operators, when the states before have the same live operators, no honest message is an abort
frame, and the last steps agree on success when each honest operator has a state. -/
theorem pureState_isSome_eq {ρ₀ ρ₁ α β : Type} (outL : ρ₀ → Mail C E) (outR : ρ₁ → Mail C E)
    (gL : ρ₀ → Mail C E → Option α) (gR : ρ₁ → Mail C E → Option β)
    (stL : C.Party → Option ρ₀) (stR : C.Party → Option ρ₁)
    (sent : C.Party → C.Party → Option (Msg E))
    (live : ∀ i, (stL i).isSome = (stR i).isSome)
    (noAbortL : ∀ e j, Msg.isAbort (outL e j) = false)
    (noAbortR : ∀ e j, Msg.isAbort (outR e j) = false)
    (hg : (∀ k, k ∉ D.1 → stL k ≠ none) → ∀ j eL eR, j ∉ D.1 → stL j = some eL → stR j = some eR →
      (gL eL (pureInbox D outL stL sent j)).isSome = (gR eR (pureInbox D outR stR sent j)).isSome) :
    ∀ j, (pureState D outL gL stL sent j).isSome = (pureState D outR gR stR sent j).isSome := by
  intro j
  have abort : ∀ {ρ : Type} (out : ρ → Mail C E) (st : C.Party → Option ρ),
      (∀ e j, Msg.isAbort (out e j) = false) →
      ((C.parties.any fun k => Msg.isAbort (pureInbox D out st sent j k)) = true ↔
        (∃ k, k ∉ D.1 ∧ st k = none) ∨ ∃ k, k ∈ D.1 ∧ Msg.isAbort (sent k j) = true) := by
    intro ρ out st no
    rw [List.any_eq_true]
    constructor
    · rintro ⟨k, -, hk⟩
      unfold pureInbox at hk
      by_cases hD : k ∈ D.1
      · exact Or.inr ⟨k, hD, by simpa [hD] using hk⟩
      · cases hs : st k with
        | none => exact Or.inl ⟨k, hD, hs⟩
        | some e => simp [hD, hs, no] at hk
    · rintro (⟨k, hD, hs⟩ | ⟨k, hD, hk⟩)
      · exact ⟨k, by simp [Committee.parties], by simp [pureInbox, hD, hs, Msg.isAbort]⟩
      · exact ⟨k, by simp [Committee.parties], by simp [pureInbox, hD, hk]⟩
  have deadIff : (∃ k, k ∉ D.1 ∧ stL k = none) ↔ ∃ k, k ∉ D.1 ∧ stR k = none := by
    constructor <;> rintro ⟨k, hk, hs⟩ <;> refine ⟨k, hk, ?_⟩ <;> have := live k
    · rw [hs] at this
      exact Option.not_isSome_iff_eq_none.1 (by simp [← this])
    · rw [hs] at this
      exact Option.not_isSome_iff_eq_none.1 (by simp [this])
  have hl := live j
  unfold pureState
  cases hL : stL j <;> cases hR : stR j
  · rfl
  · simp [hL, hR] at hl
  · simp [hL, hR] at hl
  · rename_i eL eR
    dsimp only
    by_cases hD : j ∈ D.1
    · simp [hD]
    · simp only [hD, ite_false]
      by_cases ab : (C.parties.any fun k => Msg.isAbort (pureInbox D outL stL sent j k)) = true
      · have ab' : (C.parties.any fun k => Msg.isAbort (pureInbox D outR stR sent j k)) = true := by
          rcases (abort outL stL noAbortL).1 ab with h | h
          · exact (abort outR stR noAbortR).2 (Or.inl (deadIff.1 h))
          · exact (abort outR stR noAbortR).2 (Or.inr h)
        simp only [ab, ab', ite_true, Option.isSome_none]
      · have ab' : ¬ (C.parties.any fun k => Msg.isAbort (pureInbox D outR stR sent j k)) = true := by
          intro h
          rcases (abort outR stR noAbortR).1 h with h | h
          · exact ab ((abort outL stL noAbortL).2 (Or.inl (deadIff.2 h)))
          · exact ab ((abort outL stL noAbortL).2 (Or.inr h))
        simp only [ab, ab', ite_false, Bool.false_eq_true]
        refine hg (fun k hk hs => ab ((abort outL stL noAbortL).2 (Or.inl ⟨k, hk, hs⟩)))
          j eL eR hD hL hR

/-- Suppose both cuts agree on the adversary state, live honest operators, outgoing coalition
messages and hash cache. A round without local steps gives either no state or a common adversary
state and extended hash cache. The same coalition messages determine the local results. -/
theorem cutPhase_pureRound_transports {ρ₀ α : Type} (net₀ : NetAdversary hs C E) (fuel : ℕ)
    (prog : ρ₀ → PartyM (StreamWorld hs C) C E RealSpec α) (out : ρ₀ → Mail C E)
    (g : ρ₀ → Mail C E → Option α)
    (hx : ∀ e, prog e = oneRound (pure ()) (fun _ => out e) fun _ inbox => pure (g e inbox))
    (cL cR : ((liftNet net₀).State × (C.Party → Option ρ₀)) × World hs C)
    (adversary : cL.1.1 = cR.1.1) (live : ∀ i, (cL.1.2 i).isSome = (cR.1.2 i).isSome)
    (messages : ∀ i a b c', i ∉ D.1 → c' ∈ D.1 → cL.1.2 i = some a → cR.1.2 i = some b →
      out a c' = out b c')
    (hash : cL.2.1 = cR.2.1) :
    Transports 0
      (fun x y : (net₀.State × (C.Party → Option α)) × World hs C =>
        ((∀ i, i ∉ D.1 → cL.1.2 i = none) ∧ x = ((cL.1.1, fun _ => none), cL.2) ∧
          y = ((cL.1.1, fun _ => none), cR.2)) ∨
        ∃ state' sent h', cL.2.1 ≤ h' ∧
          x = ((state', pureState D out g cL.1.2 sent), (h', cL.2.2)) ∧
          y = ((state', pureState D out g cR.1.2 sent), (h', cR.2.2)))
      (cutPhase D (liftNet net₀) (fuel + 1) prog cL) (cutPhase D (liftNet net₀) (fuel + 1) prog cR) := by
  rw [cutPhase_pureRound D (liftNet net₀) fuel prog out g hx cL,
    cutPhase_pureRound D (liftNet net₀) fuel prog out g hx cR, ← adversary]
  have noneIff : ∀ i, unitResults D cL.1.2 i = none ↔ unitResults D cR.1.2 i = none := by
    intro i
    have h := live i
    unfold unitResults
    by_cases hi : i ∈ D.1
    · simp [hi]
    · cases hl : cL.1.2 i <;> cases hr : cR.1.2 i <;> simp_all
  refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_
    (roundRest_transports D net₀ (fun _ => pure ()) (fun e _ => out e) (fun e _ inbox => g e inbox)
      cL.1.1 cL.1.2 cR.1.2 (unitResults D cL.1.2) (unitResults D cR.1.2) cL.2 cR.2
      ⟨fun h i hi => (noneIff i).1 (h i hi), fun h i hi => (noneIff i).2 (h i hi)⟩ ?_ hash)
  · rintro x y (⟨hd, rfl, rfl⟩ | ⟨state', sent, h', hle, rfl, rfl⟩)
    · refine Or.inl ⟨fun i hi => ?_, rfl, rfl⟩
      have h := hd i hi
      unfold unitResults at h
      simpa [hi] using h
    · refine Or.inr ⟨state', sent, h', hle, ?_, ?_⟩
      · rw [← funext (roundState_pure (hs := hs) D out g cL.1.2 sent)]
      · rw [← funext (roundState_pure (hs := hs) D out g cR.1.2 sent)]
  · funext c' i
    unfold roundMessages
    by_cases h : c' ∈ D.1 ∧ i ∉ D.1
    · rw [ite_eq_left h, ite_eq_left h]
      have hl := live i
      unfold unitResults
      cases ha : cL.1.2 i <;> cases hb : cR.1.2 i
      · simp [h.2, roundStep, Step.outbox]
      · simp [ha, hb] at hl
      · simp [ha, hb] at hl
      · simp only [h.2, ite_false, Option.map_some, roundStep, Step.outbox, cutRound, ha, hb]
        exact messages i _ _ c' h.2 h.1 ha hb
    · rw [ite_eq_right h, ite_eq_right h]

end Live

end ThresholdLeanXmss.Mpc
