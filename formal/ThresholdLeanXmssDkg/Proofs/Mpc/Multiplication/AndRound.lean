module

public import ThresholdLeanXmssDkg.Proofs.Mpc.RerandRel

/-!
# Network exchanges for multiplication

Collectors gather and forward contributions. Peers exchange contributions directly. Once the
circuit depth is reached, multiplication needs no exchange.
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

/-! ## The normal form of two rounds -/

section Two

variable {α ρ : Type}

/-- **Two-round program**. Local results determine the first outbox. The first inbox also
determines the second outbox, and the final step reads both inboxes. -/
def twoRound (l : OracleComp (unifSpec + hs) ρ) (out1 : ρ → Mail C E)
    (out2 : ρ × Mail C E → Mail C E)
    (post : ρ × Mail C E → Mail C E → OracleComp (unifSpec + hs) (Option α)) :
    PartyM hs C E RealSpec α :=
  localStep l >>= fun r => exchange (out1 r) >>= fun inbox => exchange (out2 (r, inbox)) >>=
    fun inbox2 => OptionT.mk (liftComp (post (r, inbox) inbox2) _)

/-- The step of an operator before the first round of a program of two rounds. -/
private def twoStep (out1 : ρ → Mail C E) (out2 : ρ × Mail C E → Mail C E)
    (post : ρ × Mail C E → Mail C E → OracleComp (unifSpec + hs) (Option α)) :
    Option ρ → Step hs C E RealSpec α
  | some r => .wait (out1 r) (exchangeResume (G := RealSpec) fun inbox =>
      exchange (out2 (r, inbox)) >>= fun inbox2 => OptionT.mk (liftComp (post (r, inbox) inbox2) _))
  | none => .done none

/-- The program of each operator in a phase of two rounds. -/
private def twoProgram (locs : C.Party → Option (OracleComp (unifSpec + hs) ρ))
    (out1 : C.Party → ρ → Mail C E) (out2 : C.Party → ρ × Mail C E → Mail C E)
    (post : C.Party → ρ × Mail C E → Mail C E → OracleComp (unifSpec + hs) (Option α))
    (i : C.Party) : PartyM hs C E RealSpec α :=
  match locs i with
  | some l => twoRound l (out1 i) (out2 i) (post i)
  | none => failure

/-- An operator that passes the first exchange keeps its local result and inbox. An abort leaves
no result. -/
def midOf (D : Coalition C) (j : C.Party) (inbox : Mail C E) : Option ρ → Option (ρ × Mail C E)
  | none => none
  | some r =>
      if j ∈ D.1 then none else if C.parties.any fun k => Msg.isAbort (inbox k) then none
      else some (r, inbox)

/-- A step with the outbox of the first round, for the messages and the inboxes. -/
def firstStep (out1 : ρ → Mail C E) : Option ρ → Step hs C E RealSpec α :=
  roundStep out1 fun _ _ => pure none

private theorem twoStep_outbox (out1 : ρ → Mail C E) (out2 : ρ × Mail C E → Mail C E)
    (post : ρ × Mail C E → Mail C E → OracleComp (unifSpec + hs) (Option α)) (r : Option ρ) :
    (twoStep out1 out2 post r).outbox = (firstStep (hs := hs) (α := α) out1 r).outbox := by
  cases r <;> rfl

private theorem twoStep_delivered (out1 : ρ → Mail C E) (out2 : ρ × Mail C E → Mail C E)
    (post : ρ × Mail C E → Mail C E → OracleComp (unifSpec + hs) (Option α)) (r : Option ρ) :
    (twoStep out1 out2 post r).delivered = (firstStep (hs := hs) (α := α) out1 r).delivered := by
  cases r <;> rfl

private theorem advance_twoRound (l : OracleComp (unifSpec + hs) ρ) (out1 : ρ → Mail C E)
    (out2 : ρ × Mail C E → Mail C E)
    (post : ρ × Mail C E → Mail C E → OracleComp (unifSpec + hs) (Option α)) :
    advance (twoRound (C := C) l out1 out2 post).run =
      l >>= fun r => pure (twoStep out1 out2 post (some r)) := by
  unfold twoRound
  rw [advance_localStep_bind]
  refine bind_congr fun r => ?_
  rw [advance_exchange_bind]
  rfl

private theorem advance_twoResume (out2 : ρ × Mail C E → Mail C E)
    (post : ρ × Mail C E → Mail C E → OracleComp (unifSpec + hs) (Option α)) (r : ρ)
    (inbox : Mail C E) :
    advance (exchangeResume (G := RealSpec) (fun inbox =>
        exchange (out2 (r, inbox)) >>= fun inbox2 =>
          OptionT.mk (liftComp (post (r, inbox) inbox2) _)) inbox) =
      if C.parties.any fun k => Msg.isAbort (inbox k) then pure (Step.done none)
      else pure (roundStep out2 post (some (r, inbox))) := by
  unfold exchangeResume
  split_ifs
  · rfl
  · rw [advance_exchange_bind]
    rfl

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- The rounds of a phase from steps that wait for one round. -/
private theorem executeRounds_roundStep (Ro : Roles hs m)
    (hpure : ∀ {β : Type} (b : β), Ro.honest (pure b) = pure b)
    (hbind : ∀ {β γ : Type} (x : OracleComp (unifSpec + hs) β)
      (f : β → OracleComp (unifSpec + hs) γ),
      Ro.honest (x >>= f) = Ro.honest x >>= fun b => Ro.honest (f b))
    (D : Coalition C) (A : NetAdversary hs C E) (fuel : ℕ) (state : A.State) {μ : Type}
    (ms : C.Party → Option μ) (out : C.Party → μ → Mail C E)
    (post : C.Party → μ → Mail C E → OracleComp (unifSpec + hs) (Option α)) :
    executeRounds Ro D A (fuel + 1) state (fun i => roundStep (out i) (post i) (ms i)) =
      if ∀ i, i ∉ D.1 → ms i = none then pure (state, fun _ => none)
      else
        Ro.adversary (A.round state fun c i =>
          if c ∈ D.1 ∧ i ∉ D.1 then (roundStep (out i) (post i) (ms i)).outbox c
          else none) >>= fun x =>
        OverPermutation.sequenceFin (fun j =>
          roundFinish Ro D post j
            (roundInbox D x.2 (fun k => roundStep (out k) (post k) (ms k)) j) (ms j)) >>=
          fun os => pure (x.1, os) := by
  rw [executeRounds]
  have done : (∀ i, i ∉ D.1 → (roundStep (out i) (post i) (ms i)).isDone) ↔
      ∀ i, i ∉ D.1 → ms i = none := by
    refine forall_congr' fun i => imp_congr_right fun _ => ?_
    cases ms i <;> simp [roundStep, Step.isDone]
  by_cases hd : ∀ i, i ∉ D.1 → ms i = none
  · rw [ite_eq_left (done.2 hd), ite_eq_left hd]
    congr 2
    funext i
    cases ms i <;> rfl
  · rw [ite_eq_right (mt done.1 hd), ite_eq_right hd, stepRound_eq, bind_assoc]
    refine bind_congr fun x => ?_
    have fin : (fun j => resumeStep Ro D j
          (roundInbox D x.2 (fun k => roundStep (out k) (post k) (ms k)) j)
          (roundStep (out j) (post j) (ms j))) =
        fun j => roundFinish Ro D post j
          (roundInbox D x.2 (fun k => roundStep (out k) (post k) (ms k)) j) (ms j) >>= fun o =>
            pure (Step.done o) := by
      funext j
      generalize roundInbox D x.2 (fun k => roundStep (out k) (post k) (ms k)) j = inbox
      cases h : ms j with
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

/-- The two-round phase runs local steps, calls the adversary and resumes from the results of
the first exchange. -/
private theorem executePhase_twoRound (Ro : Roles hs m)
    (hpure : ∀ {β : Type} (b : β), Ro.honest (pure b) = pure b)
    (hbind : ∀ {β γ : Type} (x : OracleComp (unifSpec + hs) β)
      (f : β → OracleComp (unifSpec + hs) γ),
      Ro.honest (x >>= f) = Ro.honest x >>= fun b => Ro.honest (f b))
    (D : Coalition C) (A : NetAdversary hs C E) (fuel : ℕ) (state : A.State)
    (locs : C.Party → Option (OracleComp (unifSpec + hs) ρ)) (out1 : C.Party → ρ → Mail C E)
    (out2 : C.Party → ρ × Mail C E → Mail C E)
    (post : C.Party → ρ × Mail C E → Mail C E → OracleComp (unifSpec + hs) (Option α)) :
    executePhase Ro D A (fuel + 2) state (twoProgram locs out1 out2 post) =
      OverPermutation.sequenceFin (roundLocal Ro D locs) >>= fun rs =>
        if ∀ i, i ∉ D.1 → rs i = none then pure (state, fun _ => none)
        else
          Ro.adversary (A.round state fun c i =>
            if c ∈ D.1 ∧ i ∉ D.1 then (firstStep (hs := hs) (α := α) (out1 i) (rs i)).outbox c
            else none) >>= fun x =>
          executeRounds Ro D A (fuel + 1) x.1 (fun j => roundStep (out2 j) (post j)
            (midOf D j (roundInbox D x.2 (fun k => firstStep (hs := hs) (α := α) (out1 k)
              (rs k)) j) (rs j))) := by
  have start : startSteps Ro D (twoProgram locs out1 out2 post) =
      OverPermutation.sequenceFin (roundLocal Ro D locs) >>= fun rs =>
        pure fun i => twoStep (out1 i) (out2 i) (post i) (rs i) := by
    unfold startSteps
    rw [← sequenceFin_bind_pure]
    congr 1
    funext i
    unfold roundLocal twoProgram
    by_cases hi : i ∈ D.1
    · simp [hi, twoStep]
    · cases h : locs i with
      | none =>
        simp only [hi, ite_false, pure_bind, twoStep]
        exact hpure _
      | some l =>
        simp only [hi, ite_false, advance_twoRound, hbind, hpure, bind_map_left]
  unfold executePhase
  rw [start, bind_assoc]
  refine bind_congr fun rs => ?_
  rw [pure_bind, executeRounds]
  have done : (∀ i, i ∉ D.1 → (twoStep (out1 i) (out2 i) (post i) (rs i)).isDone) ↔
      ∀ i, i ∉ D.1 → rs i = none := by
    refine forall_congr' fun i => imp_congr_right fun _ => ?_
    cases rs i <;> simp [twoStep, Step.isDone]
  by_cases hd : ∀ i, i ∉ D.1 → rs i = none
  · rw [ite_eq_left (done.2 hd), ite_eq_left hd]
    congr 2
    funext i
    cases rs i <;> rfl
  · rw [ite_eq_right (mt done.1 hd), ite_eq_right hd, stepRound_eq, bind_assoc]
    have outbox : (fun c i => if c ∈ D.1 ∧ i ∉ D.1 then
          (twoStep (out1 i) (out2 i) (post i) (rs i)).outbox c else none) =
        fun c i => if c ∈ D.1 ∧ i ∉ D.1 then
          (firstStep (hs := hs) (α := α) (out1 i) (rs i)).outbox c else none := by
      funext c i
      rw [twoStep_outbox]
    rw [outbox]
    refine bind_congr fun x => ?_
    have inbox : ∀ j, roundInbox D x.2 (fun k => twoStep (out1 k) (out2 k) (post k) (rs k)) j =
        roundInbox D x.2 (fun k => firstStep (hs := hs) (α := α) (out1 k) (rs k)) j := by
      intro j
      funext k
      simp only [roundInbox, twoStep_delivered]
    have mid : (fun j => resumeStep Ro D j
          (roundInbox D x.2 (fun k => twoStep (out1 k) (out2 k) (post k) (rs k)) j)
          (twoStep (out1 j) (out2 j) (post j) (rs j))) =
        fun j => pure (roundStep (out2 j) (post j)
          (midOf D j (roundInbox D x.2 (fun k => firstStep (hs := hs) (α := α) (out1 k)
            (rs k)) j) (rs j))) := by
      funext j
      rw [inbox j]
      generalize roundInbox D x.2 (fun k => firstStep (hs := hs) (α := α) (out1 k) (rs k)) j =
        ib
      cases h : rs j with
      | none => simp [twoStep, resumeStep, midOf, roundStep]
      | some r =>
        by_cases hj : j ∈ D.1
        · simp [twoStep, resumeStep, midOf, roundStep, hj]
        · simp only [twoStep, resumeStep, midOf, hj, ite_false, advance_twoResume]
          split_ifs
          · rw [hpure]
            rfl
          · rw [hpure]
    rw [mid, sequenceFin_pure, pure_bind, pure_bind]

end Two

/-! ## A phase of two rounds in the proof world -/

section World

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] {P ρ : Type}

/-- The local steps and the two outboxes of each operator of a cut, for a step that is a program
of two rounds at each state. -/
def cutTwo (loc : ExecState C P → OracleComp (unifSpec + StreamWorld hs C) ρ)
    (out1 : ExecState C P → ρ → Mail C E) (st : C.Party → Option (ExecState C P)) :
    (C.Party → Option (OracleComp (unifSpec + StreamWorld hs C) ρ)) × (C.Party → ρ → Mail C E) :=
  (fun i => (st i).map loc,
    fun i r => match st i with
      | some s => out1 s r
      | none => fun _ => none)

/-- The messages of the honest operators to the coalition in the first round. -/
def firstMessages (D : Coalition C)
    (loc : ExecState C P → OracleComp (unifSpec + StreamWorld hs C) ρ)
    (out1 : ExecState C P → ρ → Mail C E) (st : C.Party → Option (ExecState C P))
    (rs : C.Party → Option ρ) : C.Party → C.Party → Option (Msg E) := fun c' i =>
  if c' ∈ D.1 ∧ i ∉ D.1 then
    (firstStep (hs := StreamWorld hs C) (α := ExecState C P) ((cutTwo loc out1 st).2 i)
      (rs i)).outbox c'
  else none

/-- The results of the first round of each operator, from the messages `sent` of the
coalition. -/
def firstMids (D : Coalition C)
    (loc : ExecState C P → OracleComp (unifSpec + StreamWorld hs C) ρ)
    (out1 : ExecState C P → ρ → Mail C E) (st : C.Party → Option (ExecState C P))
    (rs : C.Party → Option ρ) (sent : C.Party → C.Party → Option (Msg E)) :
    C.Party → Option (ρ × Mail C E) := fun j =>
  midOf D j (roundInbox D sent (fun k => firstStep (hs := StreamWorld hs C) (α := ExecState C P)
    ((cutTwo loc out1 st).2 k) (rs k)) j) (rs j)

/-- The second round's local placeholder pairs the first result with an empty inbox. -/
def secondLoc (loc : ExecState C P → OracleComp (unifSpec + StreamWorld hs C) ρ) :
    ExecState C P → OracleComp (unifSpec + StreamWorld hs C) (ρ × Mail C E) :=
  fun s => (fun r => (r, fun _ => none)) <$> loc s

/-- After the local steps, the two-round phase handles the first adversary response and resumes
the second exchange. -/
def twoRest (D : Coalition C) (net : NetAdversary (StreamWorld hs C) C E)
    (loc : ExecState C P → OracleComp (unifSpec + StreamWorld hs C) ρ)
    (out1 : ExecState C P → ρ → Mail C E) (out2 : ExecState C P → ρ × Mail C E → Mail C E)
    (post : ExecState C P → ρ × Mail C E → Mail C E →
      OracleComp (unifSpec + StreamWorld hs C) (Option (ExecState C P)))
    (state : net.State) (st : C.Party → Option (ExecState C P)) (rs : C.Party → Option ρ) :
    StateT (World hs C) ProbComp (net.State × (C.Party → Option (ExecState C P))) :=
  if ∀ i, i ∉ D.1 → rs i = none then pure (state, fun _ => none)
  else
    worldRoles.adversary (net.round state (firstMessages D loc out1 st rs)) >>= fun y =>
    roundRest D net (secondLoc loc) out2 post y.1 st (firstMids D loc out1 st rs y.2)

/-- A phase of two rounds in the proof world has the normal form, for a step that is a program
of two rounds at each state. -/
theorem phase_twoRound (D : Coalition C) (net : NetAdversary (StreamWorld hs C) C E) (fuel : ℕ)
    (x : ExecM (StreamWorld hs C) C E P Unit)
    (loc : ExecState C P → OracleComp (unifSpec + StreamWorld hs C) ρ)
    (out1 : ExecState C P → ρ → Mail C E) (out2 : ExecState C P → ρ × Mail C E → Mail C E)
    (post : ExecState C P → ρ × Mail C E → Mail C E →
      OracleComp (unifSpec + StreamWorld hs C) (Option (ExecState C P)))
    (c : Cut C P (World hs C) net.State)
    (hx : ∀ i s, c.1.2 i = some s → x.runFrom s = twoRound (loc s) (out1 s) (out2 s) (post s)) :
    phase worldRoles D net (fuel + 2) x c =
      (OverPermutation.sequenceFin (roundLocal worldRoles D (cutTwo loc out1 c.1.2).1) >>=
        twoRest D net loc out1 out2 post c.1.1 c.1.2).run c.2 := by
  unfold phase
  refine Eq.trans (congrArg
    (fun p => (executePhase worldRoles D net (fuel + 2) c.1.1 p).run c.2)
    (funext fun i => ?_ : _ = twoProgram (cutTwo loc out1 c.1.2).1 (cutTwo loc out1 c.1.2).2
      (cutRound (secondLoc loc) out2 post c.1.2).2.1
      (cutRound (secondLoc loc) out2 post c.1.2).2.2)) ?_
  · cases h : c.1.2 i with
    | none => simp [twoProgram, cutTwo, h]
    | some a => simp [twoProgram, cutTwo, cutRound, h, hx i a h]
  · rw [executePhase_twoRound worldRoles (fun b => by simp [worldRoles])
      (fun x f => by simp [worldRoles])]
    refine congrArg (fun z => StateT.run z c.2) (bind_congr fun rs => ?_)
    unfold twoRest
    split_ifs
    · rfl
    · refine bind_congr fun y => ?_
      rw [executeRounds_roundStep worldRoles (fun b => by simp [worldRoles])
        (fun x f => by simp [worldRoles])]
      rfl

end World

/-! ## The steps of `and` -/

section And

variable (hash : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E]
  (K : Constants C E) {P : Type}

/-- The gates of the next AND layer at one operator. -/
def andGates (s : ExecState C P) : List (ℕ × Affine × Affine) := layerGates s.circuits s.layer

/-- The number of gates of the next AND layer. -/
def andCount (s : ExecState C P) : ℕ := (andGates s).length

/-- The left operands of the next AND layer. -/
def andX (s : ExecState C P) : Shares C Bit :=
  operandShares K s.blocks ((andGates s).map fun g => (g.1, g.2.1))

/-- The right operands of the next AND layer. -/
def andY (s : ExecState C P) : Shares C Bit :=
  operandShares K s.blocks ((andGates s).map fun g => (g.1, g.2.2))

/-- The additive share `MulRep` of the products of the operands. -/
def andV (s : ExecState C P) : ℕ → Bit := mulRep K s.ctx (andX K s) (andY K s)

/-- The gates that operator `j` collects. -/
def collectedBy (count : ℕ) (j : C.Party) : List ℕ :=
  (List.range count).filter fun g => (K.collector g).2 = j

/-- The gates that collector `κ` forwards to operator `h`. -/
def forwardedTo (count : ℕ) (κ h : C.Party) : List ℕ :=
  (collectedBy K count κ).filter fun g => h ∈ C.holders (K.collector g).1

/-- The value `u_i` of the collector reshare of `and` at one operator. -/
def andU (s : ExecState C P) (rz : PrssOutput C Bit) : ℕ → Bit := fun g =>
  andV K s g + ∑ j ∈ Finset.univ.erase s.ctx.self, rz.2 j g +
    ∑ T ∈ Finset.univ.filter (fun T => T ≠ (K.collector g).1 ∧ K.owner T = s.ctx.self), rz.1 T g

/-- The first collector outbox sends each gate's contribution to its collector. -/
def andOut1 (s : ExecState C P) (rz : PrssOutput C Bit) : Mail C E := fun j =>
  if j ≠ s.ctx.self then some (.bits ((collectedBy K (andCount s) j).map (andU K s rz))) else none

/-- The sum at the collector of gate `g`. -/
def andSum (s : ExecState C P) (rz : PrssOutput C Bit) (inbox : Mail C E) : ℕ → Bit := fun g =>
  andU K s rz g + ∑ j ∈ Finset.univ.erase s.ctx.self,
    Msg.bitAt (inbox j) ((collectedBy K (andCount s) s.ctx.self).idxOf g)

/-- The second collector outbox forwards the sums to the other holders of the filled term. -/
def andOut2 (s : ExecState C P) (m : PrssOutput C Bit × Mail C E) : Mail C E := fun h =>
  if h ≠ s.ctx.self then
    some (.bits ((forwardedTo K (andCount s) s.ctx.self h).map (andSum K s m.1 m.2)))
  else none

/-- The new sharing of the collector reshare at one operator. -/
def andZ (s : ExecState C P) (rz : PrssOutput C Bit) (inbox inbox2 : Mail C E) : Shares C Bit :=
  fun T g =>
    if s.ctx.self ∉ C.holders T ∨ andCount s ≤ g then 0
    else if T = (K.collector g).1 then
      if (K.collector g).2 = s.ctx.self then andSum K s rz inbox g
      else Msg.bitAt (inbox2 (K.collector g).2)
        ((forwardedTo K (andCount s) (K.collector g).2 s.ctx.self).idxOf g)
    else rz.1 T g

/-- The value `u_i` of the peer reshare of `and` at one operator. -/
def peerU (s : ExecState C P) (rz : PrssOutput C Bit) : ℕ → Bit := fun g =>
  andV K s g + ∑ j ∈ Finset.univ.erase s.ctx.self, rz.2 j g +
    ∑ T ∈ Finset.univ.filter (fun T => T ∉ filledTerms K ∧ K.owner T = s.ctx.self), rz.1 T g

/-- In peer mode, each operator sends its contribution to the other holders of the term it
fills. -/
def peerOut (s : ExecState C P) (rz : PrssOutput C Bit) : Mail C E := fun j =>
  if j ≠ s.ctx.self ∧ j ∈ C.holders (K.filled s.ctx.self) then
    some ((bitCodec (E := E) hash).pack (vector (andCount s) (peerU K s rz)))
  else none

/-- The new sharing of the peer reshare at one operator. -/
def peerZ (s : ExecState C P) (rz : PrssOutput C Bit) (inbox : Mail C E) : Shares C Bit :=
  fun T g =>
    if s.ctx.self ∉ C.holders T ∨ andCount s ≤ g then 0
    else if T ∈ filledTerms K then
      ∑ j ∈ Finset.univ.filter (K.filled · = T),
        if j = s.ctx.self then peerU K s rz g else (bitCodec (E := E) hash).unpack (inbox j) g
    else rz.1 T g

/-- The state of an operator after `and` with the new sharing `z`. -/
def andState (mode : ReshareMode) (s : ExecState C P) (z : Shares C Bit) : ExecState C P :=
  { s with
    blocks := s.blocks.zipIdx.map fun (w, k) T =>
      w T ++ (((andGates s).zipIdx.filter (·.1.1 = k)).map fun (_, g) => z T g)
    layer := s.layer + 1
    tuples := s.tuples ++ [(⟨andX K s, andY K s, z, andCount s, mode⟩ : Tuple C)]
    run := ⟨fun T => if s.ctx.self ∈ C.holders T then
        s.run.history T ++ ((List.range (andCount s)).filter fun g =>
          (filler K mode T g).isSome).flatMap ((bitCodec (E := E) hash).toBits ∘ z T)
      else s.run.history T, s.run.label + 1, s.run.tag⟩ }

/-- `and` after the depth is a local step. -/
theorem exec_and_skip (mode : ReshareMode) (em : Option (Emulation C)) (s : ExecState C P)
    (h : ¬ s.layer < depth s.circuits) :
    (Program.exec hash K mode em ([.and] : Program P)).runFrom s =
      pure { s with layer := s.layer + 1 } := by
  simp [Program.exec, Instr.exec, ExecM.runFrom, h]

/-- `and` in the collector mode is a program of two rounds. -/
theorem exec_and_collector (em : Option (Emulation C)) (s : ExecState C P)
    (h : s.layer < depth s.circuits) :
    (Program.exec hash K .collector em ([.and] : Program P)).runFrom s =
      twoRound (rerandDraws (E := E) hash s.ctx s.run.label (andCount s)) (andOut1 K s)
        (andOut2 K s)
        (fun m inbox2 => pure (some (andState hash K .collector s (andZ K s m.1 m.2 inbox2)))) := by
  unfold twoRound rerandDraws andState andZ andOut1 andOut2 andSum andU andV andX andY andCount
    andGates
  simp only [localStep_bind, localStep_pure, bind_assoc, pure_bind]
  simp [Program.exec, Instr.exec, ExecM.runFrom, party, realRunBuildingBlocks, prssRandomness,
    freshLabel, reshareWith, reshareCollector, record, optionT_mk_pure_some, h, collectedBy,
    forwardedTo]

/-- `and` in the peer mode is a program of one round. -/
theorem exec_and_peer (em : Option (Emulation C)) (s : ExecState C P)
    (h : s.layer < depth s.circuits) :
    (Program.exec hash K .peer em ([.and] : Program P)).runFrom s =
      oneRound (rerandDraws (E := E) hash s.ctx s.run.label (andCount s)) (peerOut hash K s)
        (fun rz inbox => pure (some (andState hash K .peer s (peerZ hash K s rz inbox)))) := by
  unfold oneRound rerandDraws andState peerZ peerOut peerU andV andX andY andCount andGates
  simp only [localStep_bind, localStep_pure, bind_assoc, pure_bind]
  simp [Program.exec, Instr.exec, ExecM.runFrom, party, realRunBuildingBlocks, prssRandomness,
    freshLabel, reshareWith, reshare, record, optionT_mk_pure_some, h]

end And

end ThresholdLeanXmss.Mpc
