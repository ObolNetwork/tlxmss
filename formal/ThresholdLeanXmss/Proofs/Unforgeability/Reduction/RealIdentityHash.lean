module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.RealIdentityCouple

/-!
# The hash calls of `D` in the real experiment

The real threshold-PRF experiment maps each computation of `D` to a computation with its log
(`realMap`). The image of `hashD C` has the lane hashing and the pointwise `F` of the scheme over
the master key, but its PRF of one term is not the PRF of the scheme. So each algorithm that reads
the PRF only through `F` agrees on the two hashes.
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

/-! ## The map of the real experiment -/

/-- The oracle of the real threshold-PRF experiment for the master key `master`. -/
def realImpl (master : MasterKey C) : QueryImpl (DistinguisherSpec C) (StateT (Log C) Rom) :=
  QueryImpl.ofLift (unifSpec + HashSpec) (StateT (Log C) Rom) +
    fun request => StateT.mk fun log => realStep true master log request

/-- A computation of a distinguisher in the real experiment, with the log of the threshold-PRF
experiment. -/
def realMap (master : MasterKey C) {β : Type} (oa : OracleComp (DistinguisherSpec C) β) : StateT (Log C) Rom β :=
  simulateQ (realImpl master) oa

/-- A computation with no query to the threshold-PRF experiment, with the log of the threshold-PRF
experiment. -/
def liftLog {β : Type} (oa : Rom β) : StateT (Log C) Rom β := liftM oa

variable (master : MasterKey C)

theorem realMap_pure {β : Type} (b : β) : realMap master (pure b : OracleComp (DistinguisherSpec C) β) = pure b :=
  simulateQ_pure _ _

theorem realMap_bind {β γ : Type} (x : OracleComp (DistinguisherSpec C) β) (f : β → OracleComp (DistinguisherSpec C) γ) :
    realMap master (x >>= f) = realMap master x >>= fun b => realMap master (f b) :=
  simulateQ_bind _ _ _

theorem liftLog_pure {β : Type} (b : β) : liftLog (C := C) (pure b) = pure b := by
  simp [liftLog]

theorem liftLog_run {β : Type} (y : Rom β) (log : Log C) : (liftLog y).run log = (fun b => (b, log)) <$> y := by
  simp [liftLog, StateT.run_monadLift]

theorem liftLog_bind {β γ : Type} (x : Rom β) (f : β → Rom γ) :
    liftLog (C := C) (x >>= f) = liftLog x >>= fun b => liftLog (f b) := by
  simp [liftLog]

/-- A coin or a hash call of `D` is the same call with the log. -/
theorem realMap_liftM_rom {β : Type} (oa : Rom β) :
    realMap master (liftM oa : OracleComp (DistinguisherSpec C) β) = liftLog oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [realMap, liftLog]
  | query_bind t k ih =>
    simp only [liftM_bind, realMap_bind, ih, liftLog_bind]
    congr 1
    rcases t with n | h
    · change simulateQ (realImpl master) (liftM ((DistinguisherSpec C).query (.inl (.inl n)))) = _
      rw [simulateQ_spec_query]
      rfl
    · change simulateQ (realImpl master) (liftM ((DistinguisherSpec C).query (.inl (.inr h)))) = _
      rw [simulateQ_spec_query]
      rfl

/-- Coins of `D` are the same coins with the log. -/
theorem realMap_liftM_prob {β : Type} (oa : ProbComp β) :
    realMap master (liftM oa : OracleComp (DistinguisherSpec C) β) = liftLog (liftM oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [realMap, liftLog]
  | query_bind n k ih =>
    simp only [liftM_bind, realMap_bind, ih, liftLog_bind]
    congr 1

/-- A query to the threshold-PRF experiment, in the real experiment. -/
theorem realMap_askB (request : Tprf.Request C) :
    realMap master (askB request) = StateT.mk fun log => realStep true master log request := by
  unfold askB realMap
  rw [simulateQ_spec_query]
  rfl

/-- `value x` is `F` of the master key. It reads no log. -/
theorem realMap_value (x : Point) :
    @realMap C master Digest (askB (.value x)) = liftLog (Tsig.F (hashRom C) master.seeds x) := by
  have h : @realMap C master Digest (askB (.value x)) =
      @StateT.mk (Log C) Rom Digest fun log => realStep true master log (.value x) :=
    realMap_askB master _
  rw [h]
  refine StateT.ext fun log => ?_
  show (do let value ← Tsig.F (hashRom C) master.seeds x; pure (value, log) : Rom (Digest × Log C)) =
    (liftLog (Tsig.F (hashRom C) master.seeds x)).run log
  rw [liftLog_run, bind_pure_comp]

/-- An accepted share is `Eval'` of the keys of the operator, with the next log. -/
theorem realMap_shareD_run (log next : Log C) (i : C.Party) (J : C.Quorum) (x : Point) (ec : Message)
    (h : log.step true (.eval i J x ec) = some next) :
    (realMap master (shareD i J x ec)).run log =
      (fun share => (share, next)) <$> evalShare (hashRom C) (master.keys i) i J x ec := by
  have hask : @realMap C master (Option Digest) (askB (.eval i J x ec)) =
      @StateT.mk (Log C) Rom (Option Digest) fun log => realStep true master log (.eval i J x ec) :=
    realMap_askB master _
  have hstep : (realStep true master log (.eval i J x ec) : Rom (Option Digest × Log C)) =
      (fun share => (some share, next)) <$> evalShare (hashRom C) (master.keys i) i J x ec := by
    simp only [realStep, h, bind_pure_comp]
    rfl
  have hmap : realMap master (shareD i J x ec) = (fun share : Option Digest => share.getD ⟨0, 0⟩) <$>
      @realMap C master (Option Digest) (askB (.eval i J x ec)) :=
    HashSig.map_monad_map (realMap master) (realMap_pure master) (realMap_bind master) _ _
  rw [hmap, hask, StateT.run_map]
  refine (congrArg (fun y => (fun p : Option Digest × Log C => (p.1.getD ⟨0, 0⟩, p.2)) <$> y) hstep).trans ?_
  rw [Functor.map_map]
  rfl

/-- An accepted corruption is the keys of the operator with the public parameter, and the next
log. -/
theorem realMap_keysD_run (log next : Log C) (publicParam : PublicParam) (i : C.Party)
    (h : log.step true (.corrupt i) = some next) :
    (realMap master (keysD publicParam i)).run log = pure ((master.keys i).withParam publicParam, next) := by
  have hask : @realMap C master (Option (OperatorKeys C)) (askB (.corrupt i)) =
      @StateT.mk (Log C) Rom (Option (OperatorKeys C)) fun log => realStep true master log (.corrupt i) :=
    realMap_askB master _
  have hstep : (realStep true master log (.corrupt i) : Rom (Option (OperatorKeys C) × Log C)) =
      pure (some (master.keys i), next) := by
    simp only [realStep, h]
    rfl
  have hmap : realMap master (keysD publicParam i) = (fun keys : Option (OperatorKeys C) =>
      (keys.getD ⟨fun _ => ⟨0, 0, 0, 0⟩, fun _ => ⟨0, 0, 0, 0⟩⟩).withParam publicParam) <$>
      @realMap C master (Option (OperatorKeys C)) (askB (.corrupt i)) :=
    HashSig.map_monad_map (realMap master) (realMap_pure master) (realMap_bind master) _ _
  rw [hmap, hask, StateT.run_map]
  refine (congrArg (fun y => (fun p : Option (OperatorKeys C) × Log C =>
    ((p.1.getD ⟨fun _ => ⟨0, 0, 0, 0⟩, fun _ => ⟨0, 0, 0, 0⟩⟩).withParam publicParam, p.2)) <$> y) hstep).trans ?_
  rw [map_pure]
  rfl

/-! ## The two hashes with the log -/

/-- The hash calls of `D` in the real experiment. -/
def hashM : Hash C (StateT (Log C) Rom) := MapMonad.mapHash (realMap master) (hashD C)

/-- The hash calls of the scheme, with the log. -/
def hashL : Hash C (StateT (Log C) Rom) := MapMonad.mapHash liftLog (hashRom C)

/-- The two hashes have one lane hashing. -/
theorem hashM_lanes : (hashM master).lanes = (hashL (C := C)).lanes := by
  funext input
  exact realMap_liftM_rom master _

/-- The two hashes have one `F`, on the seeds of `D` and on the master key. -/
theorem F_hashM : Tsig.F (hashM master) (valueSeeds C) = Tsig.F hashL master.seeds := by
  funext x
  rw [F_valueSeeds (hashM master)
    (fun x => @realMap C master Digest (askB (.value x))) (fun seed x => by
      simp only [hashM, MapMonad.mapHash, hashD]
      exact apply_ite (realMap master) _ _ _) x]
  refine (realMap_value master x).trans ?_
  exact MapMonad.F_map_monad liftLog liftLog_pure liftLog_bind (hashRom C) master.seeds x

/-! ## Algorithms that read the PRF only through `F`

The trees, the codeword and the signature of the honest quorums agree on the two hashes. -/

section Congr

variable {m : Type → Type} [Monad m] {h₁ h₂ : Hash C m} (hl : h₁.lanes = h₂.lanes)
include hl

theorem treeRoot_congr : Tsig.treeRoot h₁ = Tsig.treeRoot h₂ := by
  obtain ⟨l₁, _, _⟩ := h₁
  obtain ⟨l₂, _, _⟩ := h₂
  subst hl
  rfl

theorem treePath_congr : Tsig.treePath h₁ = Tsig.treePath h₂ := by
  obtain ⟨l₁, _, _⟩ := h₁
  obtain ⟨l₂, _, _⟩ := h₂
  subst hl
  rfl

theorem commitment_congr : Tsig.commitment h₁ = Tsig.commitment h₂ := by
  obtain ⟨l₁, _, _⟩ := h₁
  obtain ⟨l₂, _, _⟩ := h₂
  subst hl
  rfl

theorem signCodeword_congr : Tsig.signCodeword h₁ = Tsig.signCodeword h₂ := by
  obtain ⟨l₁, _, _⟩ := h₁
  obtain ⟨l₂, _, _⟩ := h₂
  subst hl
  rfl

variable {s₁ s₂ : C.Term → Seed} (hF : Tsig.F h₁ s₁ = Tsig.F h₂ s₂)
include hF

theorem thresholdPrf_congr : Tsig.thresholdPrf h₁ s₁ = Tsig.thresholdPrf h₂ s₂ := by
  funext publicParam a suffix
  cases a <;> simp only [Tsig.thresholdPrf, hF, hl]

theorem chainEnds_congr (publicParam : PublicParam) (layer : Layer) (e : UInt32) :
    Tsig.chainEnds h₁ publicParam s₁ layer e = Tsig.chainEnds h₂ publicParam s₂ layer e := by
  simp only [Tsig.chainEnds, thresholdPrf_congr hl hF, hl]

theorem topTree_congr (publicParam : PublicParam) :
    Tsig.topTree h₁ publicParam s₁ = Tsig.topTree h₂ publicParam s₂ := by
  simp only [Tsig.topTree, chainEnds_congr hl hF, treeRoot_congr hl]

theorem chainRow_congr (publicParam : PublicParam) (e : UInt32) (i : Fin V) :
    Tsig.chainRow h₁ publicParam s₁ e i = Tsig.chainRow h₂ publicParam s₂ e i := by
  simp only [Tsig.chainRow, hF, hl]

theorem bottomTree_congr (publicParam : PublicParam) (top : TopTree) (b : Fin (2 ^ LAYER_HEIGHT)) :
    Tsig.bottomTree h₁ publicParam s₁ top b = Tsig.bottomTree h₂ publicParam s₂ top b := by
  simp only [Tsig.bottomTree, chainRow_congr hl hF, hF, commitment_congr hl, treeRoot_congr hl,
    thresholdPrf_congr hl hF, treePath_congr hl, hl]

theorem honestSignature_congr (publicParam : PublicParam) (pairKeys₁ pairKeys₂ : C.Pair → Seed) (top : TopTree)
    (leafIndex : LeafIndex) (message : Message) :
    Tsig.honestSignature h₁ ⟨publicParam, s₁, pairKeys₁, top⟩ leafIndex message =
      Tsig.honestSignature h₂ ⟨publicParam, s₂, pairKeys₂, top⟩ leafIndex message := by
  simp only [Tsig.honestSignature, bottomTree_congr hl hF, thresholdPrf_congr hl hF, treePath_congr hl, hl]

end Congr

end ThresholdLeanXmss.Reduction.RealIdentity
