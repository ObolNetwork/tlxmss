module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.EndpointClassifyRun

/-!
# Proofs: each winning signature of the prepared run is classified

The win bit gives the rule of use, the freshness and an accepted verification.
A hidden top event charges a hidden top value or a fresh structural collision.
The honest top part leaves the bottom layer, which `BottomHonestTop` classifies.
-/

@[expose] public section

open OracleComp OracleSpec

namespace LeanXmssStaged.CappedChain

open XmssSecurity (BadEvent CappedTop.topBadEvent_afterKeygen
    Concrete.CacheReplay.TopQueriesCached Concrete.CacheReplay.randomOracle_cache_le
    Concrete.CacheReplay.topPartFromCache Concrete.CacheReplay.verifyFromCache_eq_of_mem_support
    Concrete.CacheReplay.verifyTop_true_queries_cached
    Concrete.CacheReplay.verify_true_verifyTop_run Concrete.CacheView.encodingHash
    Concrete.CacheView.topEncodingHash Concrete.TopBadEventOccurs Concrete.bottomRoot
    Concrete.oldKeygen_support_materializedPrecomputedKeygen Concrete.verify
    Concrete.verifyFromCache_eq_true_iff Encoding HashSpec LeafIndex Message
    Rom.AdaptiveFreshDigestCollisionWith Signature TargetSum.decodeDigest
    adaptiveFreshTopCollision_implies_structural keygenStructuralTargetInput topKeyOf
    xmssRom_cache_le)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-! ## The top layer -/

/-- A top event other than a chain event of an accepted verification is a fresh structural
collision. -/
theorem topEvent_structural (v : View) (hv : v ∈ support trajectoryProgrammedGlobalChainKeygen)
    (start final : QueryCache HashSpec) (hstart : v.cache ≤ start)
    (e : LeafIndex) (m : Message) (f : Signature)
    (hverify : (true, final) ∈ support ((simulateQ randomOracle
      (Concrete.verify v.publicKey e m f : OracleComp HashSpec Bool)).run start))
    (bot enc : Encoding)
    (hbot : TargetSum.decodeDigest (Concrete.CacheView.encodingHash final v.secretKey.parameter e
      (m, f.randomness)) = some bot)
    (henc : TargetSum.decodeDigest (Concrete.CacheView.topEncodingHash final v.secretKey.parameter
      (topKeyOf e) (forgedBottomRoot final v.secretKey.parameter e bot f, f.top.randomness)) =
        some enc)
    (ev : BadEvent) (hne : ∀ i, ev ≠ .chain i)
    (hev : TopHiddenBadEventOccurs final v.secretKey (topKeyOf e)
      (forgedBottomRoot final v.secretKey.parameter e bot f) f.top enc ev) :
    Rom.AdaptiveFreshDigestCollisionWith v.cache final
      (keygenStructuralTargetInput v.secretKey v.cache) := by
  have hold := trajectoryProgrammedGlobalChainKeygen_support_keyResult v hv
  have hparameter : v.publicKey.parameter = v.secretKey.parameter :=
    keygen_parameter_eq v.keyResult hold
  have hfinal : v.cache ≤ final := hstart.trans
    (Concrete.CacheReplay.randomOracle_cache_le _ start (true, final) hverify)
  have haccept := Concrete.CacheReplay.verifyFromCache_eq_of_mem_support v.publicKey e m f start
    final true hverify
  obtain ⟨bot', hbot', -⟩ := (Concrete.verifyFromCache_eq_true_iff _ _ _ _ _).mp haccept
  have hsame : bot' = bot := by
    rw [hparameter, hbot] at hbot'
    exact (Option.some.inj hbot').symm
  subst hsame
  obtain ⟨topCache, htopRun⟩ := Concrete.CacheReplay.verify_true_verifyTop_run v.publicKey e m f
    bot' start final final hverify hbot' le_rfl
  have hcached := Concrete.CacheReplay.verifyTop_true_queries_cached v.publicKey _ _ _ topCache
    final final htopRun le_rfl
  rw [hparameter] at hcached
  change Concrete.CacheReplay.TopQueriesCached final v.secretKey.parameter (topKeyOf e)
    (forgedBottomRoot final v.secretKey.parameter e bot' f) f.top at hcached
  have htop : Concrete.TopBadEventOccurs final v.secretKey (topKeyOf e)
      (forgedBottomRoot final v.secretKey.parameter e bot' f) f.top enc ev := by
    unfold TopHiddenBadEventOccurs at hev
    cases hsigned : v.secretKey.topSigned (topKeyOf e) with
    | none =>
        rw [hsigned] at hev
        obtain ⟨hvalid, hev⟩ := hev
        unfold Concrete.TopBadEventOccurs
        rw [hsigned]
        refine ⟨hvalid, ?_⟩
        cases ev with
        | chain i => exact absurd rfl (hne i)
        | _ => exact hev
    | some signed =>
        rw [hsigned] at hev
        exact hev
  apply adaptiveFreshTopCollision_implies_structural
  exact CappedTop.topBadEvent_afterKeygen _
    (Concrete.oldKeygen_support_materializedPrecomputedKeygen v.keyResult hold) final hfinal
    _ rfl (topKeyOf e) _ f.top enc hcached henc ev htop fun i h => absurd h (hne i)

/-! ## The bottom layer -/

-- The run is a signed source state, keeps the rule and does not return the forgery. Its
-- verification is accepted, and the forged bottom root is the honest root of a signed tree.
/-- Take a winning signature with the honest top part. Its forgery charges a hidden bottom value,
an encoding collision with a returned signature, or a fresh structural collision. -/
def BottomHonestTop : Prop :=
  ∀ (r : Outcome) (v : View) (s : Xmss.Signature) (pk : PublicKeyA) (initial st : StateE)
    (mid : QueryCache HashSpec),
    v ∈ support trajectoryProgrammedGlobalChainKeygen →
    SignedSource v pk initial st r.2 r.1.2.1.2 →
    schemeEager.Admissible r.1.2.1.2 →
    ¬ SufCma.Returned schemeEager r.1.2.1.2 r.1.2.1.1 →
    r.1.2.1.1.signature = .signature s →
    let e := toLeafIndex s.leafIndex
    let f := toSignature s
    let m := toMessage r.1.2.1.1.message
    let p := v.secretKey.parameter
    let b := topKeyOf e
    v.cache ≤ mid →
    (true, r.2) ∈ support ((simulateQ randomOracle
      (Concrete.verify v.publicKey e m f : OracleComp HashSpec Bool)).run mid) →
    ∀ bot, TargetSum.decodeDigest (Concrete.CacheView.encodingHash r.2 p e
      (m, f.randomness)) = some bot →
    forgedBottomRoot r.2 p e bot f = Concrete.bottomRoot r.2 v.secretKey b →
    f.top = Concrete.CacheReplay.topPartFromCache r.2 v.secretKey b →
    (v.secretKey.topSigned b).isSome →
    HiddenAt r v (.inl e) bot f.chainValue ∨ ReturnedEncodingCollision r v s ∨
      Rom.AdaptiveFreshDigestCollisionWith v.cache r.2
        (keygenStructuralTargetInput v.secretKey v.cache)

/-! ## The prepared run -/

/-- Each winning signature of the prepared run is classified, for each start law of `Starts`,
if the bottom layer is classified. -/
theorem classifiesPrepared_of_bottomHonestTop (hbottom : BottomHonestTop) (j : StartLaw)
    (hj : Starts j) :
    ClassifiesPrepared j := by
  intro a z hz s hwin hsig
  simp only [preparedRun, mem_support_bind_iff, mem_support_pure_iff] at hz
  obtain ⟨⟨x, v⟩, hxv, r, hr, rfl⟩ := hz
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hr
  obtain ⟨⟨y, mid⟩, hy, hr⟩ := hr
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hr
  obtain ⟨⟨won, final⟩, hwon, hr⟩ := hr
  simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hr
  subst hr
  change won = true at hwin
  change y.1.signature = .signature s at hsig
  have hs := (hj.2.2 (x, v) hxv).1
  have hv : v ∈ support trajectoryProgrammedGlobalChainKeygen := by
    rw [← OracleComp.support_eq_of_evalDistEq hj.2.1, support_map]
    exact ⟨(x, v), hxv, rfl⟩
  have hmid : x.2 ≤ mid := xmssRom_cache_le _ x.2 (y, mid) hy
  -- The run keeps a signed source state.
  simp only [runWithSigner, simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hy
  obtain ⟨⟨⟨⟨out, after⟩, log⟩, mid⟩, hrun, ⟨⟩⟩ := hy
  have hsigned := signedSource_run hv (a.main x.1.1) x.1.2 x.2 [] ⟨hs, by simp⟩ _ hrun
  simp only [List.nil_append] at hsigned
  -- The win bit.
  change out.signature = .signature s at hsig
  simp only [SufCma.checkForgery, hsig, schemeEager, schemeA, verifyA, simulateQ_bind,
    StateT.run_bind, mem_support_bind_iff] at hwon
  obtain ⟨⟨verified, final'⟩, hverify, hpure⟩ := hwon
  simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at hpure
  obtain ⟨rfl, rfl⟩ := hpure
  simp only [Bool.and_eq_true] at hwin
  obtain ⟨hdecide, hwin⟩ := hwin
  have hboth : schemeEager.Admissible log ∧ ¬ SufCma.Returned schemeEager log out := by
    simp at hdecide
    exact hdecide
  obtain ⟨hadmissible, hfresh⟩ := hboth
  rw [hwin, QueryImpl.simulateQ_add_liftM_right,
    verifyWith_eq_verify v x.1.1 hs.1.1] at hverify
  have hcache : v.cache ≤ mid := hs.2.1.trans hmid
  have hfinal : mid ≤ final := Concrete.CacheReplay.randomOracle_cache_le _ mid _ hverify
  have hsignedFinal : SignedSource v x.1.1 x.1.2 after final log :=
    ⟨hsigned.1.mono hfinal, fun e m t hmem => (hsigned.2 e m t hmem).mono hfinal⟩
  obtain ⟨bot, enc, hbot, henc, hsplit, hchain⟩ :=
    winPost_of_verify v hv mid final hcache (releaseEntries log) _ _ _ hverify
  refine ⟨hadmissible, hfresh, ⟨mid, hcache, hverify⟩, bot, enc, hbot, henc, ?_, ?_⟩
  · rintro ⟨hroot, htop, hisSome⟩
    exact hbottom (((x.1, (out, log), true), final)) v s x.1.1 x.1.2 after mid hv hsignedFinal
      hadmissible hfresh hsig hcache hverify bot hbot hroot htop hisSome
  · intro ev hev
    cases ev with
    | chain i =>
        rcases hchain i hev with hhidden | hcollision
        · exact Or.inl ⟨i, hhidden⟩
        · exact Or.inr (adaptiveFreshTopCollision_implies_structural _ _ _ hcollision)
    | _ =>
        exact Or.inr (topEvent_structural v hv mid final hcache _ _ _ hverify bot enc hbot henc _
          (fun i h => by cases h) hev)

end LeanXmssStaged.CappedChain
