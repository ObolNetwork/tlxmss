module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.RealIdentityHash

/-!
# One query of the adversary

The operators of `D` in the real threshold-PRF experiment against the operators of the scheme. The
state of `D` is the state of the scheme with the dealer `dealerD`, and the scheme has the dealer
`dealerG` of the master key. `LogInv` relates the log of the threshold-PRF experiment to the state.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.RealIdentity

open OracleComp OracleSpec
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open ThresholdLeanXmss.Tprf
open Tsig (Point Hash Keys Dealer SignerState TopTree)

variable {C : Committee}

/-- The leaf index of a bottom point. A top point has none. -/
def leafOf : Point → Option LeafIndex
  | .chain .bottom e _ _ => some e
  | .randomizer .bottom e => some e
  | _ => none

/-- The log of the threshold-PRF experiment against the corrupt operators and the bound messages of
the signing. The corrupt operators are the same, and each point with a context is a bottom point
whose leaf index has that context as its bound message. -/
def LogInv (corrupt : Finset C.Party) (bound : LeafIndex → Option Message) (log : Log C) : Prop :=
  log.corrupt = corrupt ∧ ∀ x ec, log.context x = some ec → ∃ e, leafOf x = some e ∧ bound e = some ec

/-- An accepted share of the signing is accepted by the threshold-PRF experiment. The next log
keeps `LogInv` for each larger map of bound messages that binds the leaf index to the context. -/
theorem step_eval {corrupt : Finset C.Party} {bound bound' : LeafIndex → Option Message} {log : Log C}
    (hlog : LogInv corrupt bound log) (hext : ∀ e ec, bound e = some ec → bound' e = some ec)
    {i : C.Party} {J : C.Quorum} {x : Point} {ec : Message} {e : LeafIndex} (hi : i ∉ corrupt) (hJ : i ∈ J.1)
    (hx : leafOf x = some e) (hb : bound' e = some ec) :
    ∃ next, log.step true (.eval i J x ec) = some next ∧ LogInv corrupt bound' next := by
  obtain ⟨hcorrupt, hctx⟩ := hlog
  have hsame : ∀ ec', log.context x = some ec' → ec' = ec := fun ec' h => by
    obtain ⟨e', he', hb'⟩ := hctx x ec' h
    rw [hx] at he'
    cases he'
    exact Option.some.inj ((hext _ _ hb').symm.trans hb)
  have hguard : ¬(i ∈ log.corrupt ∨ i ∉ J.1 ∨ (true = true ∧ (log.context x).any (· ≠ ec))) := by
    rintro (h | h | ⟨-, h⟩)
    · exact hi (hcorrupt ▸ h)
    · exact h hJ
    · cases hc : log.context x with
      | none => simp [hc] at h
      | some ec' => simp [hc, hsame ec' hc] at h
  refine ⟨{ log with
    queried := Function.update log.queried x (Function.update (log.queried x) ec (insert i (log.queried x ec)))
    context := Function.update log.context x (some ((log.context x).getD ec)) }, ?_, hcorrupt, fun y ec' h => ?_⟩
  · have hguard' : ¬(i ∈ log.corrupt ∨ i ∉ J.1 ∨ (True ∧ (log.context x).any (· ≠ ec))) := by simpa using hguard
    simp only [Log.step, hguard', ↓reduceIte]
  dsimp only at h
  by_cases hy : y = x
  · subst hy
    simp only [Function.update_self, Option.some.injEq] at h
    refine ⟨e, hx, hb.trans (congrArg some ?_)⟩
    cases hc : log.context y with
    | none => simpa [hc] using h
    | some ec'' => simpa [hc, hsame ec'' hc] using h
  · simp only [Function.update_of_ne hy] at h
    obtain ⟨e', he', hb'⟩ := hctx y ec' h
    exact ⟨e', he', hext _ _ hb'⟩

/-- An accepted corruption of the signing is accepted by the threshold-PRF experiment. -/
theorem step_corrupt {corrupt : Finset C.Party} {bound : LeafIndex → Option Message} {log : Log C}
    (hlog : LogInv corrupt bound log) {i : C.Party} (hcap : ¬C.t - 1 < (insert i corrupt).card) :
    ∃ next, log.step true (.corrupt i) = some next ∧ LogInv (insert i corrupt) bound next := by
  obtain ⟨hcorrupt, hctx⟩ := hlog
  refine ⟨{ log with corrupt := insert i log.corrupt }, ?_, ?_, hctx⟩
  · simp only [Log.step, hcorrupt, hcap, ↓reduceIte]
  · show insert i log.corrupt = insert i corrupt
    rw [hcorrupt]

variable (master : MasterKey C) (publicParam : PublicParam) (top : TopTree)

/-- The dealer of `D`. It holds no key. -/
def dealerD : Dealer C := ⟨publicParam, valueSeeds C, fun _ => ⟨0, 0, 0, 0⟩, top⟩

/-- The dealer of the scheme with the master key of the threshold-PRF experiment. It has the `P`
and the top tree of `dealerD`. -/
def dealerG : Dealer C := ⟨publicParam, master.seeds, master.pairKeys, top⟩

/-- The state of the scheme for a state of `D`. -/
def toG (st : SignerState C) : SignerState C := { st with dealer := dealerG master publicParam top }

/-- A share of `D` is a share of the scheme, and it keeps `LogInv` for each larger map of bound
messages that binds the leaf index to the context. -/
theorem couple_share {corrupt : Finset C.Party} {bound bound' : LeafIndex → Option Message}
    (hext : ∀ e ec, bound e = some ec → bound' e = some ec)
    {i : C.Party} {J : C.Quorum} {x : Point} {ec : Message} {e : LeafIndex} (hi : i ∉ corrupt) (hJ : i ∈ J.1)
    (hx : leafOf x = some e) (hb : bound' e = some ec) :
    Couple (LogInv corrupt bound) (fun p => LogInv corrupt bound' p.2) id (realMap master (shareD i J x ec))
      (Tsig.eval (hashRom C) ((dealerG master publicParam top).keys i) i J x ec) := by
  intro log hlog
  obtain ⟨next, hstep, hnext⟩ := step_eval hlog hext hi hJ hx hb
  refine ⟨(fun share => ⟨(share, next), hnext⟩) <$> evalShare (hashRom C) (master.keys i) i J x ec, ?_, ?_⟩
  · rw [realMap_shareD_run master log next i J x ec hstep, Functor.map_map]
  · rw [Functor.map_map]
    exact (id_map _).symm

/-- A coupling under a fact of the parameters. -/
theorem couple_assume {L α β : Type} {Inv : L → Prop} {Q : α × L → Prop} {proj : α → β} {x : StateT L Rom α}
    {y : Rom β} {P : Prop} (h : P → Couple Inv Q proj x y) : Couple (fun l => P ∧ Inv l) Q proj x y :=
  fun l hl => h hl.1 l hl.2

/-- The codeword search of `D` is the search of the scheme. It reads no log. -/
theorem signCodeword_hashM (c : Digest) (e : UInt32) (message : Message) (ρ : Digest) :
    Tsig.signCodeword (hashM master) publicParam c e message ρ =
      liftLog (Tsig.signCodeword (hashRom C) publicParam c e message ρ) := by
  rw [signCodeword_congr (hashM_lanes master), hashL,
    ← MapMonad.signCodeword_map_monad liftLog liftLog_pure liftLog_bind]

/-- Round 2 of `D` after its guards is round 2 of the scheme, for a bound leaf index. -/
theorem couple_signRound2 {corrupt : Finset C.Party} {bound : LeafIndex → Option Message} {i : C.Party}
    {J : C.Quorum} {e : LeafIndex} {message : Message} (hi : i ∉ corrupt) (hJ : i ∈ J.1)
    (hb : bound e = some message) (c : Digest) (parts : C.Party → Digest) :
    Couple (LogInv corrupt bound) (fun p => LogInv corrupt bound p.2) id
      (signRound2With (hashM master) (fun x => realMap master (shareD i J x message)) publicParam J c e message parts)
      (Tsig.signRound2 (hashRom C) ((dealerG master publicParam top).keys i) i J c e message parts) := by
  unfold signRound2With Tsig.signRound2
  rw [signCodeword_hashM]
  refine couple_bind (couple_lift _ _) fun found => ?_
  rcases found with _ | ⟨_, x⟩
  · exact couple_pure id _ fun _ hl => hl
  · refine couple_bind (couple_ofFnInOrder _ _ _ fun l => ?_) fun values => couple_pure id _ fun _ hl => hl
    split
    · exact couple_map some some (couple_share master publicParam top (fun _ _ h => h) hi hJ rfl hb)
        (fun _ _ h => h) fun _ => rfl
    · exact couple_pure id _ fun _ hl => hl

/-- A bottom tree of `D` is the bottom tree of the scheme, with the state of `D`. It reads no
log. -/
theorem bottomOnce_hashM (corrupt : Finset C.Party) (bound : LeafIndex → Option Message)
    (trees : Fin (2 ^ LAYER_HEIGHT) → Option (Option Tsig.BottomTree)) (b : Fin (2 ^ LAYER_HEIGHT)) :
    Tsig.bottomOnce (hashM master) ⟨dealerD publicParam top, corrupt, bound, trees⟩ b =
      (fun p => (p.1, (⟨dealerD publicParam top, corrupt, bound, p.2.trees⟩ : SignerState C))) <$>
        liftLog (Tsig.bottomOnce (hashRom C) ⟨dealerG master publicParam top, corrupt, bound, trees⟩ b) := by
  unfold Tsig.bottomOnce
  cases hT : trees b with
  | some tree => simp [hT, liftLog_pure]
  | none =>
    simp only [hT, dealerD, dealerG]
    rw [bottomTree_congr (hashM_lanes master) (F_hashM master), hashL,
      ← MapMonad.bottomTree_map_monad liftLog liftLog_pure liftLog_bind, liftLog_bind, map_bind]
    simp only [liftLog_pure, map_pure]

/-- A bottom tree of the scheme keeps the dealer, the corruptions and the bound messages. -/
theorem bottomOnce_dealerG (corrupt : Finset C.Party) (bound : LeafIndex → Option Message)
    (trees : Fin (2 ^ LAYER_HEIGHT) → Option (Option Tsig.BottomTree)) (b : Fin (2 ^ LAYER_HEIGHT)) :
    Tsig.bottomOnce (hashRom C) ⟨dealerG master publicParam top, corrupt, bound, trees⟩ b =
      (fun p => (p.1, toG master publicParam top ⟨dealerD publicParam top, corrupt, bound, p.2.trees⟩)) <$>
        Tsig.bottomOnce (hashRom C) ⟨dealerG master publicParam top, corrupt, bound, trees⟩ b := by
  unfold Tsig.bottomOnce
  cases hT : trees b with
  | some tree => simp [toG, hT]
  | none => simp [toG, hT]

/-- The state of `D` after a bottom tree, with the facts that the tree keeps. -/
def AfterTree (corrupt : Finset C.Party) (bound : LeafIndex → Option Message)
    (q : (Option Tsig.BottomTree × SignerState C) × Log C) : Prop :=
  (q.1.2.dealer = dealerD publicParam top ∧ q.1.2.corrupt = corrupt ∧ q.1.2.bound = bound) ∧
    LogInv corrupt bound q.2

/-- A bottom tree of `D` against the bottom tree of the scheme. -/
theorem couple_bottomOnce (corrupt : Finset C.Party) (bound : LeafIndex → Option Message)
    (trees : Fin (2 ^ LAYER_HEIGHT) → Option (Option Tsig.BottomTree)) (b : Fin (2 ^ LAYER_HEIGHT)) :
    Couple (LogInv corrupt bound) (AfterTree publicParam top corrupt bound)
      (fun p => (p.1, toG master publicParam top p.2))
      (Tsig.bottomOnce (hashM master) ⟨dealerD publicParam top, corrupt, bound, trees⟩ b)
      (Tsig.bottomOnce (hashRom C) ⟨dealerG master publicParam top, corrupt, bound, trees⟩ b) := by
  have hc := couple_map (Q₁ := fun p => LogInv corrupt bound p.2) (Q₂ := AfterTree publicParam top corrupt bound)
    (proj₂ := fun p => (p.1, toG master publicParam top p.2))
    (fun p => (p.1, (⟨dealerD publicParam top, corrupt, bound, p.2.trees⟩ : SignerState C)))
    (fun p => (p.1, toG master publicParam top ⟨dealerD publicParam top, corrupt, bound, p.2.trees⟩))
    (couple_lift (LogInv corrupt bound) (Tsig.bottomOnce (hashRom C) ⟨dealerG master publicParam top, corrupt, bound, trees⟩ b))
    (fun _ _ hl => ⟨⟨rfl, rfl, rfl⟩, hl⟩) fun _ => rfl
  rw [← bottomOnce_dealerG] at hc
  rw [bottomOnce_hashM]
  exact hc

/-- In one query of the adversary, the operators of `D` in the real experiment give the answer of
the operators of the scheme, and the next states keep `LogInv`. Under `LogInv`, the threshold-PRF
experiment accepts each share and each corruption of `D`. So the defaults of `shareD` and `keysD`
never occur. -/
theorem couple_answer (corrupt : Finset C.Party) (bound : LeafIndex → Option Message)
    (trees : Fin (2 ^ LAYER_HEIGHT) → Option (Option Tsig.BottomTree)) (request : Tsig.Request C) :
    Couple (LogInv corrupt bound)
      (fun p => p.1.2.dealer = dealerD publicParam top ∧ LogInv p.1.2.corrupt p.1.2.bound p.2)
      (fun r => (r.1, toG master publicParam top r.2))
      (realMap master (answerWith (hashD C) shareD (keysD publicParam) ⟨dealerD publicParam top, corrupt, bound, trees⟩ request))
      (Tsig.answer (hashRom C) (toG master publicParam top ⟨dealerD publicParam top, corrupt, bound, trees⟩) request) := by
  rw [MapMonad.answerWith_map_monad (realMap master) (realMap_pure master) (realMap_bind master),
    show toG master publicParam top ⟨dealerD publicParam top, corrupt, bound, trees⟩ =
      ⟨dealerG master publicParam top, corrupt, bound, trees⟩ from rfl]
  change Couple _ _ _ (answerWith (hashM master) _ _ _ request) _
  cases request with
  | corrupt i =>
    simp only [answerWith, Tsig.answer]
    split_ifs with hcap
    · exact couple_pure _ _ fun _ hl => ⟨rfl, hl⟩
    · intro log hlog
      obtain ⟨next, hstep, hnext⟩ := step_corrupt hlog hcap
      refine ⟨pure ⟨((some ((dealerG master publicParam top).keys i),
        ⟨dealerD publicParam top, insert i corrupt, bound, trees⟩), next), rfl, hnext⟩, ?_, ?_⟩
      · rw [StateT.run_bind, realMap_keysD_run master log next publicParam i hstep]
        simp
        rfl
      · simp
        rfl
  | tree b =>
    simp only [answerWith, Tsig.answer]
    refine couple_bind (couple_bottomOnce master publicParam top corrupt bound trees b) fun a => ?_
    obtain ⟨t, d', c', b', tr'⟩ := a
    simp only [AfterTree]
    refine couple_assume fun h => ?_
    obtain ⟨rfl, rfl, rfl⟩ := h
    rcases t with _ | tree
    · exact couple_pure _ _ fun _ hl => ⟨rfl, hl⟩
    · simp only [toG, dealerD, dealerG]
      rw [F_hashM, hashL, ← MapMonad.F_map_monad liftLog liftLog_pure liftLog_bind]
      exact couple_bind (couple_lift _ _) fun _ => couple_pure _ _ fun _ hl => ⟨rfl, hl⟩
  | round1 i J e message =>
    simp only [answerWith, Tsig.answer]
    split_ifs with hg
    · exact couple_pure _ _ fun _ hl => ⟨rfl, hl⟩
    · simp only [not_or, Option.any_eq_true, ne_eq, not_exists, not_and, not_not] at hg
      obtain ⟨hi, hJ, hany⟩ := hg
      have hext : ∀ e' ec, bound e' = some ec → Function.update bound e (some message) e' = some ec := by
        intro e' ec h
        by_cases he : e' = e
        · subst he
          have hec : ec = message := by simpa using hany ec h
          rw [Function.update_self, hec]
        · rw [Function.update_of_ne he, h]
      exact couple_bind (couple_share master publicParam top hext hi hJ rfl (Function.update_self ..))
        fun _ => couple_pure _ _ fun _ hl => ⟨rfl, hl⟩
  | round2 i J e message parts =>
    simp only [answerWith, Tsig.answer]
    split_ifs with hg
    · exact couple_pure _ _ fun _ hl => ⟨rfl, hl⟩
    · simp only [not_or, not_not] at hg
      obtain ⟨hi, hJ, hb⟩ := hg
      refine couple_bind (couple_bottomOnce master publicParam top corrupt bound trees _) fun a => ?_
      obtain ⟨t, d', c', b', tr'⟩ := a
      simp only [AfterTree]
      refine couple_assume fun h => ?_
      obtain ⟨rfl, rfl, rfl⟩ := h
      rcases t with _ | tree
      · exact couple_pure _ _ fun _ hl => ⟨rfl, hl⟩
      · exact couple_bind (couple_share master publicParam top (fun _ _ h => h) hi hJ rfl hb) fun own =>
          couple_bind (couple_signRound2 master publicParam top hi hJ hb _ _) fun _ =>
            couple_pure _ _ fun _ hl => ⟨rfl, hl⟩

end ThresholdLeanXmss.Reduction.RealIdentity
