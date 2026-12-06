module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Start

/-!
# One round of the network

The proof expresses a round as local steps, an exchange with the adversary and final local
steps. Symmetric pair pads realize the honest operators' targets.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-! ## The one-time pads -/

/-- In characteristic two, symmetric pair pads realize any family of targets whose sum is zero.
Pairs incident to a single root suffice. -/
theorem exists_pad {R : Type} [AddCommGroup R] (two : ∀ x : R, x + x = 0) {α : Type}
    [DecidableEq α] (H : Finset α) (e : α → R) (sum : ∑ i ∈ H, e i = 0) :
    ∃ pad : α → α → R, (∀ i j, pad i j = pad j i) ∧ ∀ i ∈ H, ∑ j ∈ H.erase i, pad i j = e i := by
  rcases H.eq_empty_or_nonempty with rfl | ⟨r, hr⟩
  · exact ⟨fun _ _ => 0, fun _ _ => rfl, by simp⟩
  refine ⟨fun i j => if i = r then e j else if j = r then e i else 0, ?_, ?_⟩
  · intro i j
    by_cases hi : i = r <;> by_cases hj : j = r <;> simp [hi, hj]
  · intro i hi
    by_cases h : i = r
    · subst h
      have total : e i + ∑ j ∈ H.erase i, e j = 0 := by rw [Finset.add_sum_erase H e hi, sum]
      simpa using add_left_cancel (a := e i) (total.trans (two (e i)).symm)
    · have mem : r ∈ H.erase i := Finset.mem_erase.2 ⟨Ne.symm h, hr⟩
      simp [h, Finset.sum_ite_eq', mem]

/-! ## The normal form of one round -/

section Round

variable {α ρ : Type}

/-- **One-round program**. The local result determines the outbox, and the final step reads that
result and the inbox. -/
def oneRound (l : OracleComp (unifSpec + hs) ρ) (out : ρ → Mail C E)
    (post : ρ → Mail C E → OracleComp (unifSpec + hs) (Option α)) : PartyM hs C E RealSpec α :=
  localStep l >>= fun r => exchange (out r) >>= fun inbox =>
    OptionT.mk (liftComp (post r inbox) _)

/-- The step of an operator before the round, from the result of its local steps. An operator with
no result aborted. -/
def roundStep (out : ρ → Mail C E)
    (post : ρ → Mail C E → OracleComp (unifSpec + hs) (Option α)) :
    Option ρ → Step hs C E RealSpec α
  | some r => .wait (out r)
      (exchangeResume (G := RealSpec) fun inbox => OptionT.mk (liftComp (post r inbox) _))
  | none => .done none

/-- The program of each operator in a phase of one round. An operator with no local steps has no
state. -/
def roundProgram (locs : C.Party → Option (OracleComp (unifSpec + hs) ρ))
    (out : C.Party → ρ → Mail C E)
    (post : C.Party → ρ → Mail C E → OracleComp (unifSpec + hs) (Option α)) (i : C.Party) :
    PartyM hs C E RealSpec α :=
  match locs i with
  | some l => oneRound l (out i) (post i)
  | none => failure

variable {m : Type → Type} [Monad m]

/-- The local steps of operator `i` before the round. -/
def roundLocal (Ro : Roles hs m) (D : Coalition C)
    (locs : C.Party → Option (OracleComp (unifSpec + hs) ρ)) (i : C.Party) : m (Option ρ) :=
  if i ∈ D.1 then pure none else
    match locs i with
    | some l => some <$> Ro.honest l
    | none => pure none

/-- The last local steps of operator `j` after the round, with the inbox `inbox`. It aborts on an
abort frame. -/
def roundFinish (Ro : Roles hs m) (D : Coalition C)
    (post : C.Party → ρ → Mail C E → OracleComp (unifSpec + hs) (Option α)) (j : C.Party)
    (inbox : Mail C E) : Option ρ → m (Option α)
  | none => pure none
  | some r =>
      if j ∈ D.1 then pure none
      else if C.parties.any fun k => Msg.isAbort (inbox k) then pure none
      else Ro.honest (post j r inbox)

/-- The step of an operator in a round, as `stepRound` has it. -/
def resumeStep (Ro : Roles hs m) (D : Coalition C) (j : C.Party) (inbox : Mail C E) :
    Step hs C E RealSpec α → m (Step hs C E RealSpec α)
  | .done out => pure (.done out)
  | .wait _ resume => if j ∈ D.1 then pure (.done none) else Ro.honest (advance (resume inbox))
  | .call _ _ => pure (.done none)

/-- One round with the step of each operator as `resumeStep`. -/
theorem stepRound_eq (Ro : Roles hs m) (D : Coalition C) (A : NetAdversary hs C E)
    (state : A.State) (steps : C.Party → Step hs C E RealSpec α) :
    stepRound Ro D A state steps =
      Ro.adversary (A.round state fun c i =>
        if c ∈ D.1 ∧ i ∉ D.1 then (steps i).outbox c else none) >>= fun x =>
      OverPermutation.sequenceFin (fun j =>
        resumeStep Ro D j (roundInbox D x.2 steps j) (steps j)) >>= fun steps' =>
      pure (x.1, steps', x.2) := by
  unfold stepRound
  refine bind_congr fun x => ?_
  obtain ⟨state', sent⟩ := x
  show (OverPermutation.sequenceFin _ >>= _) = _
  congr 1
  congr 1
  funext j
  unfold roundInbox
  cases steps j <;> simp only [resumeStep]

omit [Monad m] in
/-- The local steps of a program of one round, up to the round. -/
theorem advance_oneRound (l : OracleComp (unifSpec + hs) ρ) (out : ρ → Mail C E)
    (post : ρ → Mail C E → OracleComp (unifSpec + hs) (Option α)) :
    advance (oneRound (C := C) l out post).run = l >>= fun r => pure (roundStep out post (some r)) := by
  unfold oneRound
  rw [advance_localStep_bind]
  refine bind_congr fun r => ?_
  rw [advance_exchange_bind]
  rfl

omit [Monad m] in
/-- The last local steps of a program of one round, after the round. -/
theorem advance_resume (post : ρ → Mail C E → OracleComp (unifSpec + hs) (Option α)) (r : ρ)
    (inbox : Mail C E) :
    advance (exchangeResume (G := RealSpec)
        (fun inbox => OptionT.mk (liftComp (post r inbox) _)) inbox) =
      if C.parties.any fun k => Msg.isAbort (inbox k) then pure (Step.done none)
      else post r inbox >>= fun o => pure (Step.done o) := by
  unfold exchangeResume
  split_ifs
  · rfl
  · show advance (liftComp (post r inbox) (PartySpec hs C E RealSpec)) = _
    rw [← bind_pure (liftComp (post r inbox) (PartySpec hs C E RealSpec)),
      advance_liftComp_bind]
    rfl

variable [LawfulMonad m]

/-- The first steps of a phase of one round, from the results of the local steps. -/
theorem startSteps_oneRound (Ro : Roles hs m)
    (hpure : ∀ {β : Type} (b : β), Ro.honest (pure b) = pure b)
    (hbind : ∀ {β γ : Type} (x : OracleComp (unifSpec + hs) β)
      (f : β → OracleComp (unifSpec + hs) γ),
      Ro.honest (x >>= f) = Ro.honest x >>= fun b => Ro.honest (f b))
    (D : Coalition C) (locs : C.Party → Option (OracleComp (unifSpec + hs) ρ))
    (out : C.Party → ρ → Mail C E)
    (post : C.Party → ρ → Mail C E → OracleComp (unifSpec + hs) (Option α)) :
    startSteps Ro D (roundProgram locs out post) =
      OverPermutation.sequenceFin (roundLocal Ro D locs) >>= fun rs =>
        pure fun i => roundStep (out i) (post i) (rs i) := by
  unfold startSteps
  rw [← sequenceFin_bind_pure]
  congr 1
  funext i
  unfold roundLocal roundProgram
  by_cases hi : i ∈ D.1
  · simp [hi, roundStep]
  · cases h : locs i with
    | none =>
      simp only [hi, ite_false, pure_bind, roundStep]
      exact hpure _
    | some l =>
      simp only [hi, ite_false, advance_oneRound, hbind, hpure, bind_map_left]

/-- The honest operators run their local steps. If any honest state remains, the adversary sees
the coalition's messages before the operators finish the round. -/
theorem executePhase_oneRound (Ro : Roles hs m)
    (hpure : ∀ {β : Type} (b : β), Ro.honest (pure b) = pure b)
    (hbind : ∀ {β γ : Type} (x : OracleComp (unifSpec + hs) β)
      (f : β → OracleComp (unifSpec + hs) γ),
      Ro.honest (x >>= f) = Ro.honest x >>= fun b => Ro.honest (f b))
    (D : Coalition C) (A : NetAdversary hs C E) (fuel : ℕ) (state : A.State)
    (locs : C.Party → Option (OracleComp (unifSpec + hs) ρ)) (out : C.Party → ρ → Mail C E)
    (post : C.Party → ρ → Mail C E → OracleComp (unifSpec + hs) (Option α)) :
    executePhase Ro D A (fuel + 1) state (roundProgram locs out post) =
      OverPermutation.sequenceFin (roundLocal Ro D locs) >>= fun rs =>
        if ∀ i, i ∉ D.1 → rs i = none then pure (state, fun _ => none)
        else
          Ro.adversary (A.round state fun c i =>
            if c ∈ D.1 ∧ i ∉ D.1 then (roundStep (out i) (post i) (rs i)).outbox c
            else none) >>= fun x =>
          OverPermutation.sequenceFin (fun j =>
            roundFinish Ro D post j
              (roundInbox D x.2 (fun k => roundStep (out k) (post k) (rs k)) j) (rs j)) >>=
            fun os => pure (x.1, os) := by
  unfold executePhase
  rw [startSteps_oneRound Ro hpure hbind, bind_assoc]
  refine bind_congr fun rs => ?_
  rw [pure_bind, executeRounds]
  have done : (∀ i, i ∉ D.1 → (roundStep (out i) (post i) (rs i)).isDone) ↔
      ∀ i, i ∉ D.1 → rs i = none := by
    refine forall_congr' fun i => imp_congr_right fun _ => ?_
    cases rs i <;> simp [roundStep, Step.isDone]
  by_cases hd : ∀ i, i ∉ D.1 → rs i = none
  · rw [ite_eq_left (done.2 hd), ite_eq_left hd]
    congr 2
    funext i
    cases rs i <;> rfl
  · rw [ite_eq_right (mt done.1 hd), ite_eq_right hd, stepRound_eq, bind_assoc]
    refine bind_congr fun x => ?_
    have fin : (fun j => resumeStep Ro D j
          (roundInbox D x.2 (fun k => roundStep (out k) (post k) (rs k)) j)
          (roundStep (out j) (post j) (rs j))) =
        fun j => roundFinish Ro D post j
          (roundInbox D x.2 (fun k => roundStep (out k) (post k) (rs k)) j) (rs j) >>= fun o =>
            pure (Step.done o) := by
      funext j
      generalize roundInbox D x.2 (fun k => roundStep (out k) (post k) (rs k)) j = inbox
      cases h : rs j with
      | none => simp [roundStep, resumeStep, roundFinish]
      | some r =>
        by_cases hj : j ∈ D.1
        · simp [roundStep, resumeStep, roundFinish, hj]
        · simp only [roundStep, resumeStep, roundFinish, hj, ite_false, advance_resume]
          split_ifs
          · rw [hpure, pure_bind]
          · rw [hbind]
            exact bind_congr fun o => hpure _
    rw [fin, sequenceFin_bind_pure, bind_assoc, bind_assoc]
    refine bind_congr fun os => ?_
    rw [pure_bind, pure_bind]
    show executeRounds Ro D A fuel x.1 (fun i => Step.done (os i)) = _
    rw [executeRounds_done]
    · rfl
    · intro i
      trivial

end Round

/-! ## A phase of one round in the proof world -/

section World

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] {P ρ : Type}

/-- The local steps, the outbox and the last steps of each operator of a cut, for a step that is a
program of one round at each state. -/
def cutRound {ρ₀ α : Type} (loc : ρ₀ → OracleComp (unifSpec + StreamWorld hs C) ρ)
    (out : ρ₀ → ρ → Mail C E)
    (post : ρ₀ → ρ → Mail C E → OracleComp (unifSpec + StreamWorld hs C) (Option α))
    (st : C.Party → Option ρ₀) :
    (C.Party → Option (OracleComp (unifSpec + StreamWorld hs C) ρ)) × (C.Party → ρ → Mail C E) ×
      (C.Party → ρ → Mail C E → OracleComp (unifSpec + StreamWorld hs C) (Option α)) :=
  (fun i => (st i).map loc,
    fun i r => match st i with
      | some s => out s r
      | none => fun _ => none,
    fun i r inbox => match st i with
      | some s => post s r inbox
      | none => pure none)

/-- With a surviving honest state, the remainder of the round calls the adversary and runs the
honest operators' final steps. -/
def roundRest {ρ₀ α : Type} (D : Coalition C) (net : NetAdversary (StreamWorld hs C) C E)
    (loc : ρ₀ → OracleComp (unifSpec + StreamWorld hs C) ρ)
    (out : ρ₀ → ρ → Mail C E)
    (post : ρ₀ → ρ → Mail C E → OracleComp (unifSpec + StreamWorld hs C) (Option α))
    (state : net.State) (st : C.Party → Option ρ₀) (rs : C.Party → Option ρ) :
    StateT (World hs C) ProbComp (net.State × (C.Party → Option α)) :=
  if ∀ i, i ∉ D.1 → rs i = none then pure (state, fun _ => none)
  else
    worldRoles.adversary (net.round state fun c' i =>
      if c' ∈ D.1 ∧ i ∉ D.1 then
        (roundStep ((cutRound loc out post st).2.1 i) ((cutRound loc out post st).2.2 i)
          (rs i)).outbox c'
      else none) >>= fun y =>
    OverPermutation.sequenceFin (fun j =>
      roundFinish worldRoles D (cutRound loc out post st).2.2 j
        (roundInbox D y.2 (fun k => roundStep ((cutRound loc out post st).2.1 k)
          ((cutRound loc out post st).2.2 k) (rs k)) j) (rs j)) >>=
      fun os => pure (y.1, os)

/-- A one-round phase in the proof world executes the honest local steps followed by the
remainder of the exchange. -/
def roundForm (D : Coalition C) (net : NetAdversary (StreamWorld hs C) C E)
    (loc : ExecState C P → OracleComp (unifSpec + StreamWorld hs C) ρ)
    (out : ExecState C P → ρ → Mail C E)
    (post : ExecState C P → ρ → Mail C E →
      OracleComp (unifSpec + StreamWorld hs C) (Option (ExecState C P)))
    (state : net.State) (st : C.Party → Option (ExecState C P)) :
    StateT (World hs C) ProbComp (net.State × (C.Party → Option (ExecState C P))) :=
  OverPermutation.sequenceFin (roundLocal worldRoles D (cutRound loc out post st).1) >>=
    roundRest D net loc out post state st

/-- A phase of one round in the proof world has the normal form, for a step that is a program of
one round at each state. -/
theorem phase_oneRound (D : Coalition C) (net : NetAdversary (StreamWorld hs C) C E) (fuel : ℕ)
    (x : ExecM (StreamWorld hs C) C E P Unit)
    (loc : ExecState C P → OracleComp (unifSpec + StreamWorld hs C) ρ)
    (out : ExecState C P → ρ → Mail C E)
    (post : ExecState C P → ρ → Mail C E →
      OracleComp (unifSpec + StreamWorld hs C) (Option (ExecState C P)))
    (hx : ∀ s, x.runFrom s = oneRound (loc s) (out s) (post s))
    (c : Cut C P (World hs C) net.State) :
    phase worldRoles D net (fuel + 1) x c = (roundForm D net loc out post c.1.1 c.1.2).run c.2 := by
  unfold roundForm roundRest
  unfold phase
  refine Eq.trans (congrArg
    (fun p => (executePhase worldRoles D net (fuel + 1) c.1.1 p).run c.2)
    (funext fun i => ?_ : _ = roundProgram (cutRound loc out post c.1.2).1
      (cutRound loc out post c.1.2).2.1 (cutRound loc out post c.1.2).2.2)) ?_
  · cases h : c.1.2 i <;> simp [roundProgram, cutRound, h, hx]
  · rw [executePhase_oneRound worldRoles (fun b => by simp [worldRoles])
      (fun x f => by simp [worldRoles])]

/-- The coins and the lazy hash oracles, with no stream oracle. -/
def hashImpl : QueryImpl (unifSpec + hs) (StateT hs.QueryCache ProbComp) := fun t =>
  match t with
  | .inl n => StateT.lift (query (spec := unifSpec) n)
  | .inr x => hs.randomOracle x

/-- A computation with no call of the stream oracle runs on the cache of the hash oracles alone,
and it keeps the cache of the streams. So the step of an admitted adversary is one computation in
the two runs when the caches of the hash oracles are equal. -/
theorem simulateQ_liftStreams {β : Type} (oa : OracleComp (unifSpec + hs) β) (w : World hs C) :
    (simulateQ worldImpl (Dkg.liftStreams (C := C) oa)).run w =
      (fun r => (r.1, (r.2, w.2))) <$> (simulateQ hashImpl oa).run w.1 := by
  induction oa using OracleComp.inductionOn generalizing w with
  | pure b => simp [Dkg.liftStreams]
  | query_bind t k ih =>
    have step : Dkg.liftStreams (C := C) (liftM (OracleSpec.query t) >>= k) =
        (match t with
          | .inl n => liftM (OracleSpec.query (spec := unifSpec + StreamWorld hs C) (.inl n))
          | .inr x => liftM (OracleSpec.query (spec := unifSpec + StreamWorld hs C)
              (.inr (.inl x)))) >>= fun r => Dkg.liftStreams (C := C) (k r) := by
      rcases t with n | x <;> simp [Dkg.liftStreams]
    rw [step]
    rcases t with n | x
    · simp [worldImpl, hashImpl, ih]
    · simp [worldImpl, hashImpl, ih]

end World

end ThresholdLeanXmss.Mpc
