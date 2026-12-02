module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationRight
public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.MarginalCoupling

/-!
# Proofs: the joint start from two marked laws

The law of the view alone does not give the joint start.
It drops the seeds and the full words of the commitments and of the top bases.
The marked view law keeps these words on the side of the source.
The marked stable law keeps them through the stable coupling of the model key generation.
The two laws give the joint start.
-/

@[expose] public section

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational

namespace LeanXmssStaged.CappedChain

open XmssSecurity (HashSpec relTriple_of_evalDist_map_eq_general relTriple_trans_exists)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-! ## The two marked laws -/

/-- The marks of a start of the source are those of a public start.

The marks are the parameter, the seeds, the commitments and the side entries of the warm cache. -/
def sideMatchesD (z : Input × View) (r : RightStart) : Prop :=
  z.1.1.2.key.publicParam = r.key.publicParam ∧
  z.1.1.2.key.seed = r.key.seed ∧
  (∀ e : Fin UInt32.size, z.1.1.1.commitments[e] =
    Xmss.halfOf 0 (HashSig.ofOutputLanes (r.commitmentWords e))) ∧
  (∀ u, z.2.cache u = none → z.1.2 u = r.side u) ∧
  ∀ u, z.2.cache u ≠ none → r.side u = none

/-- The marked view law states that the start law couples with the law of the public start.
The coupling has one view and the marks of the source. -/
def markedViewLaw (j : StartLaw) : Prop :=
  RelTriple j rightStartLaw (fun z r => z.2 = r.view ∧ sideMatchesD z r)

/-- The marked stable law states that the public start couples with a public start and an
independent table. The coupling has the stable relation of the views and equal marks. -/
def markedStableLaw : Prop :=
  RelTriple rightStartLaw
    (do let r ← rightStartLaw
        let t ← independentGlobalChainValueTable
        pure (r, t))
    (fun l y =>
      ProgrammedGlobalChainKeygenBaseHighStableRelation l.view ((y.1.view, y.2), y.1.edgeHigh) ∧
      y.1.view ∈ support trajectoryProgrammedGlobalChainKeygen ∧
      l.seeds = y.1.seeds ∧ l.topWords = y.1.topWords ∧
      l.commitmentWords = y.1.commitmentWords ∧
      l.key = y.1.key ∧ l.side = y.1.side)

/-- The two marked laws give the joint start. -/
theorem jointStart_of_marked {j : StartLaw} (hview : markedViewLaw j)
    (hstable : markedStableLaw) : JointStart j := by
  refine relTriple_post_mono (relTriple_trans_exists hview hstable) ?_
  rintro z y ⟨l, ⟨hv, hparameter, hseed, hcommitments, hside, hcached⟩,
    hrelation, hsupport, -, -, hwords, hkey, hsides⟩
  refine ⟨hv ▸ hrelation, hsupport, hkey ▸ hparameter, hkey ▸ hseed, ?_, ?_, ?_⟩
  · intro e
    rw [← hwords]
    exact hcommitments e
  · intro u hu
    rw [← hsides]
    exact hside u hu
  · intro u hu
    rw [← hsides]
    exact hcached u hu

/-! ## The marked view law as an equality in law -/

/-- The marks of a start of the source. The side entries are the entries of the warm cache at
the inputs that the cache of the view does not have. -/
noncomputable def sourceMark (z : Input × View) :=
  (z.1.1.2.key.publicParam, z.1.1.2.key.seed, z.1.1.1.commitments,
    QueryCache.ofFn fun u => if (z.2.cache u).isNone then z.1.2 u else none)

/-- The marks of a public start. -/
noncomputable def rightMark (r : RightStart) :=
  (r.key.publicParam, r.key.seed,
    Vector.ofFn fun e => Xmss.halfOf 0 (HashSig.ofOutputLanes (r.commitmentWords e)), r.side)

/-- Equal marks give the relation of the marks. -/
theorem sideMatchesD_of_mark (z : Input × View) (r : RightStart)
    (hmark : sourceMark z = rightMark r) : sideMatchesD z r := by
  unfold sourceMark rightMark at hmark
  obtain ⟨hparameter, hmark⟩ := Prod.mk.inj hmark
  obtain ⟨hseed, hmark⟩ := Prod.mk.inj hmark
  obtain ⟨hcommitments, hcache⟩ := Prod.mk.inj hmark
  refine ⟨hparameter, hseed, ?_, ?_, ?_⟩
  · intro e
    rw [hcommitments, Fin.getElem_fin, Vector.getElem_ofFn]
  · intro u hu
    have h := congrArg (fun c : QueryCache HashSpec => c u) hcache
    simp only [QueryCache.ofFn_apply, hu, Option.isNone_none, ite_true] at h
    exact h
  · intro u hu
    obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.mp hu
    have h := congrArg (fun c : QueryCache HashSpec => c u) hcache
    simp only [QueryCache.ofFn_apply, ho, Option.isNone_some, Bool.false_eq_true, ite_false] at h
    exact h.symm

/-- The marked start. The view of a start with its marks has the law of the view of the
public start with its marks. It is `ViewLaw` with the words that `ViewLaw` drops. -/
def MarkedStart (W : ProbComp Input) (view : Input → View) : Prop :=
  (fun x => (view x, sourceMark (x, view x))) <$> W =ᵈ
    (fun r : RightStart => (r.view, rightMark r)) <$> rightStartLaw

/-- The marked start gives the marked view law of the start law `(x, view x)`. -/
theorem markedViewLaw_of_markedStart (W : ProbComp Input) (view : Input → View)
    (h : MarkedStart W view) : markedViewLaw ((fun x => (x, view x)) <$> W) := by
  classical
  unfold markedViewLaw
  rw [← id_map rightStartLaw]
  refine relTriple_map (relTriple_post_mono
    (relTriple_of_evalDist_map_eq_general W rightStartLaw _ _ h) ?_)
  intro x r heq
  exact ⟨congrArg Prod.fst heq, sideMatchesD_of_mark _ _ (congrArg Prod.snd heq)⟩

end LeanXmssStaged.CappedChain
