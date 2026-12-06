module

public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.DealerClear
public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.Game
public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.Natural

/-!
# The tree of the dealer with the free hash calls

The tree of the dealer calls only the oracles that the hash calls call, and circuits that agree with
`Th` on the inputs of the MPC compute their reference with each such hash.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.Hash.Keccak (lanesBytes)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee}

/-! ## The free hash calls -/

/-- A call of the lanes or of the PRF. -/
inductive HashQuery
  | lanes (x : Array UInt64)
  | prf (seed : Seed) (x : Tsig.Point)

/-- The oracles of the free hash calls. -/
def hashQuerySpec : OracleSpec HashQuery
  | .lanes _ => Lanes4
  | .prf _ _ => Digest

/-- The free hash calls, with no mask. -/
def freeHash : Tsig.Hash C (OracleComp hashQuerySpec) :=
  ⟨fun x => (liftM (hashQuerySpec.query (.lanes x)) : OracleComp hashQuerySpec Lanes4),
    fun seed x => (liftM (hashQuerySpec.query (.prf seed x)) : OracleComp hashQuerySpec Digest),
    fun _ _ _ _ => pure ⟨0, 0⟩⟩

/-- The answers of the free hash calls from the hash calls `hash`. -/
def hashQueryImpl {κ : Type} {spec : OracleSpec κ} (hash : Tsig.Hash C (OracleComp spec)) :
    QueryImpl hashQuerySpec (OracleComp spec)
  | .lanes x => hash.lanes x
  | .prf seed x => hash.prf seed x

/-- The tree of the dealer calls only the oracles that the lanes and the PRF call. -/
theorem dealerTree_allQueries {κ : Type} {spec : OracleSpec κ} {Q : κ → Prop}
    (hash : Tsig.Hash C (OracleComp spec)) (hl : ∀ x, AllQueriesSatisfy (hash.lanes x) Q)
    (hp : ∀ seed x, AllQueriesSatisfy (hash.prf seed x) Q) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (tree : Tree) :
    AllQueriesSatisfy (dealerTree hash publicParam seeds tree) Q := by
  have e1 : mapHash (fun {_} oa => simulateQ (hashQueryImpl hash) oa) freeHash =
      (⟨hash.lanes, hash.prf, fun _ _ _ _ => pure ⟨0, 0⟩⟩ : Tsig.Hash C (OracleComp spec)) := by
    simp only [mapHash, freeHash, simulateQ_pure]
    congr 1
    · funext x
      exact simulateQ_spec_query (impl := hashQueryImpl hash) (HashQuery.lanes x)
    · funext seed x
      exact simulateQ_spec_query (impl := hashQueryImpl hash) (HashQuery.prf seed x)
  have e2 : dealerTree hash publicParam seeds tree =
      dealerTree (⟨hash.lanes, hash.prf, fun _ _ _ _ => pure ⟨0, 0⟩⟩ : Tsig.Hash C (OracleComp spec))
        publicParam seeds tree := rfl
  rw [e2, ← e1, ← map_dealerTree (simulateQ_isMonadHom (hashQueryImpl hash))]
  refine AllQueriesSatisfy.simulateQ (allQueriesSatisfy_of_forall (P := fun _ => True)
    (fun _ => trivial) _) fun t _ => ?_
  cases t with
  | lanes x => exact hl x
  | prf seed x => exact hp seed x

/-! ## The circuits with another hash -/

private theorem chain_baseMpcInput (publicParam : PublicParam) (layer : Layer) (e : UInt32)
    (mu : Fin (CHAIN_LENGTH - 1)) (i : Fin V) (value : Digest) :
    BaseMpcInput (lanesBytes (thInput publicParam (.chain layer e mu)
      #[value.lo, value.hi, i.val.toUInt64, 0])) :=
  Or.inl (Or.inl ⟨publicParam, layer, e, i, mu, value, rfl⟩)

private theorem commitment_baseMpcInput (publicParam : PublicParam) (layer : Layer) (e : UInt32)
    (ρ : Digest) :
    BaseMpcInput (lanesBytes #[publicParam.lo, publicParam.hi,
      (Tsig.tweak 7 1 (layerHi layer 0) e).lo, (Tsig.tweak 7 1 (layerHi layer 0) e).hi, ρ.lo, ρ.hi,
      0, 0]) := by
  cases layer with
  | bottom => exact Or.inl (Or.inr ⟨publicParam, e, ρ, rfl⟩)
  | top => exact Or.inr ⟨publicParam, e, ρ, rfl⟩

/-- The circuits compute the blocks with each hash that agrees on the inputs of the table. -/
theorem RowCircuitsCompute.of_agree {circuits : RowCircuits} {hash hash' : Tsig.Hash C Id}
    (hcomp : RowCircuitsCompute circuits hash)
    (hagree : ∀ x, BaseMpcInput (lanesBytes x) → hash'.lanes x = hash.lanes x) :
    RowCircuitsCompute circuits hash' := by
  intro publicParam kind F
  rw [hcomp publicParam kind F]
  cases kind with
  | chainRow layer e i =>
    simp only [RowKind.reference, chainStep, th, hagree _ (chain_baseMpcInput _ _ _ _ _ _)]
  | commitment layer e =>
    simp only [RowKind.reference, commitmentAt, hagree _ (commitment_baseMpcInput _ _ _ _)]

section

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.SufCma (runIn)
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.Hash.Keccak (lanesBytes)
open OracleComp OracleSpec ENNReal

variable {C : Committee}

/-! ## The induction on `main` -/

section Main

variable {E : Type} {good : World HashSpec C → Prop}

/-- The oracles of `main` with two programs of the ceremonies have one law in each context, when
the two programs have one law in each context. -/
theorem ceremonyImpl_lawEq (up : ∀ w w', good w → w ≤ w' → good w') {ι₀ : Type}
    {hs₀ : OracleSpec ι₀}
    (Φ : ∀ {α}, OracleComp (unifSpec + hs₀) α → OracleComp (unifSpec + StreamWorld HashSpec C) α)
    (hΦ : Cslib.IsMonadHom (OracleComp (unifSpec + hs₀))
      (OracleComp (unifSpec + StreamWorld HashSpec C)) Φ)
    (hash : Hash C (OracleComp (unifSpec + hs₀))) (circuits : RowCircuits) (settings : Settings)
    (D : Coalition C) (ceremonies : ℕ)
    (progL progR : ℕ → Tree → OracleComp (unifSpec + hs₀) (C.Party → PartyM hs₀ C E RealSpec GenTree))
    (monitor : (C.Party → Option (Tsig.Keys C)) → Tree → (C.Party → Option GenTree) →
      OracleComp (unifSpec + hs₀) Bool)
    {X : AuxOracle hs₀ C} (A : CeremonyAdversary hs₀ C E X)
    (hprog : ∀ session tree, LawEq good (Φ (progL session tree)) (Φ (progR session tree)))
    (t : ((unifSpec + hs₀) + ((CeremonySpec C + X.spec) + StateSpec A.net.State)).Domain)
    (s : CeremonyState C A.net.State X.State) :
    LawEq good
      (Φ ((ceremonyImpl publicRoles hash circuits settings D ceremonies progL monitor A t).run s))
      (Φ ((ceremonyImpl publicRoles hash circuits settings D ceremonies progR monitor A t).run s)) := by
  rcases t with ((n | x) | ((tree | x) | (_ | state)))
  · exact LawEq.refl _ _
  · exact LawEq.refl _ _
  · show LawEq good
      (Φ ((ceremonyRequest publicRoles hash circuits settings D ceremonies progL monitor A.net
        tree).run s))
      (Φ ((ceremonyRequest publicRoles hash circuits settings D ceremonies progR monitor A.net
        tree).run s))
    unfold ceremonyRequest
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs with hlt
    · simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, hΦ.map_bind]
      exact LawEq.bind up (hprog _ _) fun _ => LawEq.refl _ _
    · exact LawEq.refl _ _
  · exact LawEq.refl _ _
  · exact LawEq.refl _ _
  · exact LawEq.refl _ _

end Main

end

section

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.Hash.Keccak (lanesBytes)
open OracleComp OracleSpec ENNReal

variable {C : Committee}

/-- The clear evaluation of `treeGen` with all leaf keys on the seeds `seeds` and on the second
seeds `second` does not fail and outputs the tree of the dealer on `seeds`, for each fixed hash
that the circuits compute. -/
theorem treeGen_clear_dealer {ι : Type} {hs : OracleSpec ι} (hash : Tsig.Hash C Id)
    (seeds : C.Term → Seed) (second : Option (C.Term → Seed)) (circuits : RowCircuits)
    (hcomp : RowCircuitsCompute circuits hash) (size : ℕ) (hsize : 0 < size)
    (publicParam : PublicParam) (tree : Tree) :
    (fun s => (s.failed, s.pub.output)) <$>
        (treeGen (C := C) circuits size publicParam tree (2 ^ LAYER_HEIGHT)).clearFrom
          (pureHash (hs := hs) hash) seeds second (ClearState.start ⟨[], none⟩) =
      pure (false, some (dealerTree hash publicParam seeds tree).run) := by
  have hcer := clear_batches_two (hs := hs) hash seeds second circuits publicParam
    (chunks size (genKinds tree (2 ^ LAYER_HEIGHT))) [] []
  have hvals : ((chunks size (genKinds tree (2 ^ LAYER_HEIGHT))).map fun ks => ks.map fun k =>
      (circuits publicParam k).eval (kindInput hash seeds k)).flatten =
      (genKinds tree (2 ^ LAYER_HEIGHT)).map fun k =>
        (k.reference hash publicParam fun p => (Tsig.F hash seeds p).run).run := by
    rw [← List.map_flatten, chunks_flatten size hsize]
    exact List.map_congr_left fun k _ => hcomp publicParam k _
  rw [hvals, List.nil_append] at hcer
  unfold Program.clearFrom treeGen ceremonyProgram
  rw [List.foldlM_append, chunks_map, List.flatMap_map,
    show (ClearState.start (⟨[], none⟩ : GenPub)) = ⟨[], [], [], 0, ([], []), ⟨[], none⟩, [], false⟩
      from rfl, hcer, pure_bind]
  simp only [List.foldlM_cons, List.foldlM_nil, bind_pure]
  unfold Instr.clearStep
  simp only [Bool.false_eq_true, ↓reduceIte, Instr.clear, simulateQ_bind, simulateQ_treeRoot,
    simulateQ_pure, pure_bind, Option.map_some, genOpened_dealer, map_pure]
  rw [dealerTree_run]

end

section Reads

variable {Th : HashInput → HashOutput}

/-- With the clear evaluation of `treeGen` and the dealer tree both settled in a world with the
table of `Th`, the clear evaluation does not fail and its output is the dealer tree. -/
theorem clear_output_eq_of_reads
    (hashT : Tsig.Hash C (OracleComp (unifSpec + StreamWorld HashSpec C)))
    (lanesQ : ∀ x, AllQueriesSatisfy (hashT.lanes x) (IsWorldHash HashSpec C))
    (prfQ : ∀ seed x, AllQueriesSatisfy (hashT.prf seed x) (IsWorldHash HashSpec C))
    (lanesTh : ∀ h : (t : (unifSpec + StreamWorld HashSpec C).Domain) →
        (unifSpec + StreamWorld HashSpec C).Range t,
      (∀ b, BaseMpcInput b → h (.inr (.inl b)) = Th b) →
        ∀ x, BaseMpcInput (lanesBytes x) → evalAt h (hashT.lanes x) = (fixedHash C Th).lanes x)
    (circuits : RowCircuits) (hcomp : RowCircuitsCompute circuits (fixedHash C Th)) (size : ℕ)
    (hsize : 0 < size) (publicParam : PublicParam) (seeds : C.Term → Seed) (tree : Tree)
    {w : World HashSpec C} (hw : baseCache Th ≤ w.1) {cs : ClearState GenPub} {t : GenTree}
    (hcs : Settled w (Program.clear hashT seeds
      (treeGen (C := C) circuits size publicParam tree (2 ^ LAYER_HEIGHT)) ⟨[], none⟩) cs)
    (ht : Settled w (dealerTree hashT publicParam seeds tree) t) :
    cs.failed = false ∧ cs.pub.output = some t := by
  have qT := dealerTree_allQueries hashT lanesQ prfQ publicParam seeds tree
  have qC : AllQueriesSatisfy (Program.clear hashT seeds
      (treeGen (C := C) circuits size publicParam tree (2 ^ LAYER_HEIGHT)) ⟨[], none⟩)
      (IsWorldHash HashSpec C) := allQueries_clearFrom hashT lanesQ prfQ seeds none _ _
  have hc : ∀ x v, w.1 x = some v → worldAnswers w (.inr (.inl x)) = v := worldAnswers_hash
  have eT := Settled.evalAt qT _ hc ht
  have eC := Settled.evalAt qC _ hc hcs
  set h := worldAnswers w
  set hh : Tsig.Hash C Id := ⟨fun x => evalAt h (hashT.lanes x),
    fun seed x => evalAt h (hashT.prf seed x),
    fun key x message J => evalAt h (hashT.mask key x message J)⟩ with hhDef
  have hmap : mapHash (fun {_} oa => simulateQ (fixImpl h) oa) hashT =
      pureHash (hs := StreamWorld HashSpec C) hh := by
    simp only [mapHash, pureHash, simulateQ_fixImpl, hhDef]
    rfl
  have hth : ∀ b, BaseMpcInput b → h (.inr (.inl b)) = Th b := fun b hb =>
    hc b (Th b) (baseCache_le_apply Th hw hb)
  have hcomp' : RowCircuitsCompute circuits hh :=
    hcomp.of_agree fun x hx => lanesTh h hth x hx
  have key := treeGenComputesDealer (hs := StreamWorld HashSpec C) circuits hh hcomp' size hsize
    publicParam seeds tree
  have vC : simulateQ (fixImpl h) (Program.clear hashT seeds
      (treeGen (C := C) circuits size publicParam tree (2 ^ LAYER_HEIGHT)) ⟨[], none⟩) =
      Program.clear (pureHash hh) seeds
        (treeGen (C := C) circuits size publicParam tree (2 ^ LAYER_HEIGHT)) ⟨[], none⟩ := by
    unfold Program.clear
    rw [simulateQ_clearFrom, hmap]
  have vT : simulateQ (fixImpl h) (dealerTree hashT publicParam seeds tree) =
      pure (dealerTree hh publicParam seeds tree).run := by
    rw [map_dealerTree (simulateQ_isMonadHom (fixImpl h)), hmap]
    exact (map_dealerTree isMonadHom_pureId hh publicParam seeds tree).symm
  rw [simulateQ_fixImpl, eC] at vC
  rw [simulateQ_fixImpl, eT] at vT
  have t₁ : t = (dealerTree hh publicParam seeds tree).run := (pure_inj _ _).1 vT
  have all : (pure (cs.failed, cs.pub.output) : OracleComp (unifSpec + StreamWorld HashSpec C) _) =
      pure (false, some (dealerTree hh publicParam seeds tree).run) := by
    rw [← key, ← vC, map_pure]
  have e := (pure_inj _ _).1 all
  rw [t₁]
  exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

end Reads

end ThresholdLeanXmss.Dkg.TreeGeneration
