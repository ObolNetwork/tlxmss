module

public import ThresholdLeanXmssTest.Dkg.TablePaths
public import ThresholdLeanXmssTest.Dkg.Fixture

/-!
# The instructions on a singleton's successful top path

The operator holds every term.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount

open ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable
attribute [local irreducible] LAYER_HEIGHT

variable {E P : Type} (aes : Aes) [Field E] [Algebra Bit E] (K : Constants single E)
abbrev SoloPartyQueries.H := hiddenHash (romHash single aes) noCoalition

open SoloPartyQueries (H)
abbrev SoloPartyQueries.W := worldCharge single

open SoloPartyQueries (W)

theorem single_holds (i : single.Party) (T : single.Term) : i ∈ single.holders T := by
  have ht : T.1 = ∅ := Finset.card_eq_zero.mp T.2
  simp [Committee.holders, ht]

theorem single_terms : single.terms.length = 1 := by
  rw [terms_length_eq]
  decide

private theorem exactPointList (key : Seed) (ps : List Tsig.Point) :
    ExactCalls W (ps.flatMapM fun x => bitsOfDigest <$> (H aes).prf key x) ps.length := by
  induction ps with
  | nil => exact tracks_pure _ rfl
  | cons x xs ih =>
    rw [List.flatMapM_cons, List.length_cons, Nat.add_comm]
    refine ((prf_exact aes noCoalition key x).map bitsOfDigest).bind fun v => ?_
    exact ih.bind (m := 0) fun _ => tracks_pure _ rfl

private theorem inputExact (b : Block) (a : ExecState single P) :
    ExactCalls W (inputLocal (H aes) b a) b.points.length := by
  unfold inputLocal
  simp only [single_holds, ite_true]
  simpa only [List.map_const', List.sum_replicate_nat, single_terms, Nat.one_mul] using
    exactCalls_mapM (fun T : single.Term => b.points.flatMapM fun x =>
      bitsOfDigest <$> (H aes).prf (a.ctx.keys.seed T) x) (fun _ => b.points.length)
      (fun T => exactPointList aes (a.ctx.keys.seed T) b.points) single.terms

variable (em : Option (Emulation single))
abbrev SoloPartyQueries.exec (program : Program P) (st : ExecState single P) :=
  (Program.exec (H aes) K .peer em program).runFrom st

open SoloPartyQueries (exec)

def emptyOutputs (st : ExecState single P) : Prop :=
  (∀ b ∈ st.births, b.2.outputs = []) ∧ st.tuples = []

private theorem singleInput (b : Block) (sel : P → ℕ) (a : ExecState single P)
    (h : ∀ p, (b.circuit (sel p)).outputs = []) (ha : emptyOutputs a) :
    Solo W (exec aes K em [.input b sel] a) b.points.length 0 emptyOutputs := by
  rw [exec, exec_input, zeroRound]
  refine (solo_local _ (inputExact aes b a) (fun _ _ => trivial)).bind (m := 0) (s := 0) ?_
  intro r _
  apply solo_pure
  refine ⟨?_,ha.2⟩
  intro v hv
  change v ∈ a.births ++ [_] at hv
  rcases List.mem_append.mp hv with hv | hv
  · exact ha.1 v hv
  · obtain rfl := List.mem_singleton.mp hv
    exact h _

/-- A list of inputs in the singleton top batch shares each point once. -/
theorem singleInputs (bs : List (Block × (P → ℕ))) (a : ExecState single P)
    (h : ∀ b ∈ bs, ∀ p, (b.1.circuit (b.2 p)).outputs = []) (ha : emptyOutputs a) :
    Solo W (exec aes K em (bs.map fun b => .input b.1 b.2) a)
      (bs.map fun b => b.1.points.length).sum 0 emptyOutputs := by
  induction bs generalizing a with
  | nil => exact solo_pure _ ha
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons, exec]
    rw [runFrom_cons]
    refine (singleInput aes K em b.1 b.2 a (h b List.mem_cons_self) ha).bind (s := 0) (m := (bs.map fun b => b.1.points.length).sum) ?_
    exact fun st hl => ih st (fun x hx => h _ (List.mem_cons_of_mem _ hx)) hl

private theorem outputs_nil (a : ExecState single P) (h : emptyOutputs a) : circuitOutputs a.circuits = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  rintro ⟨ci,k⟩ hcb
  have hm : ci ∈ a.circuits := by
    rw [← List.zipIdx_map_fst (l := a.circuits) (i := 0)]
    exact List.mem_map.mpr ⟨(ci,k),hcb,rfl⟩
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
  simp [h.1 b hb]

private theorem singleRerand (a : ExecState single P) (hp : a.pending.2 = 0) (ht : a.tuples = []) :
    Solo W (exec aes K em [.rerand] a) 0 1 (fun b => (b.tuples.map (·.count)).sum = 0) := by
  rw [exec, exec_rerand]
  have hout (rz) : Msg.isAbort (rerandOut (H aes) K a rz onlyOperator) = false := by
    simp [rerandOut, only_eq a.ctx.self, Msg.isAbort]
  have hl : ExactCalls W (rerandDraws (E := E) (H aes) a.ctx a.run.label a.pending.2) 0 := by
    unfold rerandDraws
    simp only [hp, single_holds, ite_true, bitCodec, prgBits, List.range_zero, List.mapM_nil, pure_bind]
    have hj (j : single.Party) : j = a.ctx.self := (only_eq j).trans (only_eq _).symm
    simp [hj]
    exact tracks_pure _ rfl
  unfold oneRound
  refine (solo_local _ hl (fun _ _ => trivial)).bind (m := 0) (s := 1) ?_
  intro rz _
  refine (solo_exchange (rerandOut (H aes) K a rz) (hout rz)).bind (m := 0) (s := 0) ?_
  intro ib _
  change Solo W (pure (rerandState (H aes) K a rz ib)) _ _ _
  apply solo_pure
  simp [rerandState, hp, ht]

private theorem singleCheck (a : ExecState single P) (ht : (a.tuples.map (·.count)).sum = 0) :
    Solo W (exec aes K em [.check] a) 0 0 (fun _ => True) := by
  have he : exec aes K em [.check] a = pure a := by
    simp [exec, ExecM.runFrom, Program.exec, Instr.exec, party, checkViews, ht]
  rw [he]
  exact solo_pure _ trivial

private theorem singleOpen (store : List (List Bit) → P → P) (a : ExecState single P) :
    Solo W (exec aes K em [.open store] a) 0 1 (fun _ => True) := by
  rw [exec, exec_open, oneRound]
  have ho (T : single.Term) : K.owner T = a.ctx.self := (only_eq _).trans (only_eq _).symm
  have hd : ExactCalls W (openDigests (H aes) K a.ctx.self (openedShares em a) a.pending.2) 0 := by
    simp [openDigests,ho]
    exact tracks_pure _ rfl
  refine (solo_local _ hd (fun _ _ => trivial)).bind (m := 0) (s := 1) ?_
  intro ds _
  refine (solo_exchange (openOut K a.ctx.self (openedShares em a) a.pending.2 ds) ?_).bind (m := 0) (s := 0) ?_
  · simp [Mpc.openOut, only_eq a.ctx.self, Msg.isAbort]
  intro ib _
  have ok (ds : List Seed) : openOk K a.ctx.self ib ds := fun T h => (h (single_holds _ T)).elim
  simp [Mpc.openCheck, single_holds, ok]
  exact solo_pure _ trivial

/-- After the PRFs the zero-width top batch performs precisely two rounds and returns a state. -/
theorem singleBatchTail (a : ExecState single P) (ha : emptyOutputs a) (store : List (List Bit) → P → P) :
    Solo W (exec aes K em [.out,.rerand,.check,.open store] a) 0 2 (fun _ => True) := by
  rw [exec, runFrom_cons, exec_out, pure_bind, runFrom_cons]
  let st := outStep K a
  have hr := singleRerand aes K em st (by simp [st,outStep,outputs_nil a ha]) ha.2
  refine hr.bind (m := 0) (s := 1) ?_
  intro b hb
  rw [runFrom_cons]
  exact (singleCheck aes K em b hb).bind fun z _ => singleOpen aes K em store z

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount
