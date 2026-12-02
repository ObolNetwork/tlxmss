module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.EndpointClassifyProof

/-!
# Proofs: the bottom layer of a winning signature with the honest top part

At a fresh leaf index, the fresh classification chooses a hidden value below the end, or a bad
event. At a signed leaf index, the rule of use gives one returned signature. The strong
classification against it gives a hidden value before its codeword, an encoding collision, or a
bad event. `BottomStructural` charges the bad events to a fresh structural collision.
-/

@[expose] public section

open OracleComp OracleSpec

namespace LeanXmssStaged.CappedChain

open XmssSecurity (BadEvent ChainIndex Concrete.CacheReplay.authenticationPath_climbs_to_root
    Concrete.CacheReplay.leafHash_recovered_signWithEncoding
    Concrete.CacheReplay.randomOracle_cache_le Concrete.CacheReplay.signWithEncoding
    Concrete.CacheView.chainStep Concrete.CacheView.digestAt Concrete.CacheView.encodingHash
    Concrete.CacheView.encodingInput_cached_of_decode_some Concrete.CacheView.keyChainStep_inl
    Concrete.CacheView.leafHash Concrete.CacheView.nodeAt Concrete.FreshLeafIndexBadEventOccurs
    Concrete.SameLeafIndexBadEventOccurs Concrete.keygen_chainWalk_eq_of_cache_le
    Concrete.oldKeygen_support_materializedPrecomputedKeygen
    Concrete.precomputedKeygen_support_consistent Concrete.verify Digit Encoding HashSpec
    LeafIndex Message Randomness Rom.AdaptiveFreshDigestCollisionWith SecretKey
    SecretKey.keyChainStart_inl Signature TargetSum.Valid TargetSum.decodeDigest
    TargetSum.decodeDigest_eq_some_iff TargetSum.enumerateSuffixPositions Wots.signChain
    classify_sameLeafIndex_forgery keygenChainValueTable keygenStructuralTargetInput)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-! ## The returned signatures in the record -/

/-- A signature entry of the record comes from a signature entry of the log. -/
theorem exists_of_mem_releaseEntries_sign {log : SLog} {e : LeafIndex} {m : Message}
    {t : Signature}
    (h : (⟨.sign e m, some (.signature t)⟩ :
      (_ : ModelRequest) × Option ModelAnswer) ∈ releaseEntries log) :
    ∃ e' m' t', (⟨.sign e' m', some (.signature t')⟩ : (_ : RequestA) × Option AnswerA) ∈ log ∧
      toLeafIndex e' = e ∧ toMessage m' = m ∧ toSignature t' = t := by
  simp only [releaseEntries, List.mem_filterMap] at h
  obtain ⟨⟨q, a⟩, hmem, heq⟩ := h
  rcases q with b | ⟨e', m'⟩ | ⟨e', m'⟩ | ⟨e', m'⟩ <;>
    rcases a with _ | ⟨d⟩ | ⟨e'', seed⟩ | ⟨r, w⟩ | ⟨t'⟩ <;> simp at heq
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
  exact ⟨e', m', t', hmem, rfl, rfl, rfl⟩

theorem toLeafIndex_injective : Function.Injective toLeafIndex := fun a b h => by
  rw [← ofLeafIndex_toLeafIndex a, h, ofLeafIndex_toLeafIndex]

/-- The rule of use gives at most one signing request at each leaf index. -/
theorem eq_of_admissibleA {log : SLog} (h : AdmissibleA log)
    {a b : (_ : RequestA) × Option AnswerA} (ha : a ∈ log) (hb : b ∈ log) {k : Xmss.LeafIndex}
    (hka : signedLeaf a.1 = some k) (hkb : signedLeaf b.1 = some k) : a = b := by
  induction log with
  | nil => cases ha
  | cons c l ih =>
      unfold AdmissibleA at h
      have hl : AdmissibleA l := by
        unfold AdmissibleA
        cases hc : signedLeaf c.1 <;> simp_all
      have hnot : ∀ d ∈ l, signedLeaf c.1 = some k → signedLeaf d.1 = some k → False := by
        intro d hd hc hdk
        simp only [List.map_cons, List.filterMap_cons, hc, List.nodup_cons] at h
        exact h.1 (List.mem_filterMap.mpr ⟨d.1, List.mem_map_of_mem hd, hdk⟩)
      rcases List.mem_cons.mp ha with ha' | ha' <;> rcases List.mem_cons.mp hb with hb' | hb'
      · exact ha'.trans hb'.symm
      · exact (hnot b hb' (ha' ▸ hka) hkb).elim
      · exact (hnot a ha' (hb' ▸ hkb) hka).elim
      · exact ih hl ha' hb'

/-- A bottom value below the end and before the codeword of each returned signature at its leaf
index is outside the record. -/
theorem not_released_of_before (c : QueryCache HashSpec) (sk : SecretKey) (log : SLog)
    (e : Xmss.LeafIndex) (i : ChainIndex) (d : Digit) (hbelow : BelowEnd d)
    (h : ∀ m t, (⟨.sign e m, some (.signature t)⟩ : (_ : RequestA) × Option AnswerA) ∈ log →
      ∀ x, TargetSum.decodeDigest (Concrete.CacheView.encodingHash c sk.parameter (toLeafIndex e)
        (toMessage m, (toSignature t).randomness)) = some x → d < x i) :
    ¬ Released c sk (releaseEntries log) (i, .inl (toLeafIndex e), d) := by
  refine (not_released_bottom_iff c sk _ i _ d hbelow).mpr fun m t x hmem hdecode => ?_
  obtain ⟨e', m', t', hmem', he, rfl, rfl⟩ := exists_of_mem_releaseEntries_sign hmem
  cases toLeafIndex_injective he
  exact h m' t' hmem' x hdecode

/-- An honest bottom value in a larger cache is the value of the table of the view. -/
theorem honestBottom_eq_table (v : View) (hv : v ∈ support trajectoryProgrammedGlobalChainKeygen)
    (c : QueryCache HashSpec) (hle : v.cache ≤ c) (e : LeafIndex) (i : ChainIndex) (d : Digit) :
    Wots.signChain (Concrete.CacheView.chainStep c v.secretKey.parameter e i) d
        (v.secretKey.chainStart e i) = v.table (i, .inl e, d) := by
  have hold := trajectoryProgrammedGlobalChainKeygen_support_keyResult v hv
  have hwalk := Concrete.keygen_chainWalk_eq_of_cache_le _ hold c hle (.inl e) i
    d.val (Nat.le_pred_of_lt d.isLt)
  rw [← trajectoryProgrammedGlobalChainKeygen_support_table v hv]
  unfold globalKeygenChainValueTable keygenChainValueTable
  simp only [Concrete.CacheView.keyChainStep_inl, SecretKey.keyChainStart_inl] at hwalk ⊢
  exact hwalk.symm

/-- Two signatures with the same parts are equal. -/
theorem signature_eq_of {a b : Signature} (hrandomness : a.randomness = b.randomness)
    (hvalues : a.chainValue = b.chainValue) (hpath : a.authPath = b.authPath)
    (htop : a.top = b.top) : a = b := by
  cases a
  cases b
  simp_all

/-! ## The structural events -/

/-- The bottom bad events of an accepted verification are fresh structural collisions.

- A fresh-leaf-index event other than a chain event.
- An event against an honest signature at the same leaf index, other than an encoding event.
  A chain event has a forged value other than the honest one. -/
def BottomStructural : Prop :=
  ∀ (v : View), v ∈ support trajectoryProgrammedGlobalChainKeygen →
  ∀ (start final : QueryCache HashSpec), v.cache ≤ start →
  ∀ (e : LeafIndex) (m : Message) (f : Signature),
    (true, final) ∈ support ((simulateQ randomOracle
      (Concrete.verify v.publicKey e m f : OracleComp HashSpec Bool)).run start) →
  ∀ bot, TargetSum.decodeDigest (Concrete.CacheView.encodingHash final v.secretKey.parameter e
    (m, f.randomness)) = some bot →
  let p := v.secretKey.parameter
  let collision := Rom.AdaptiveFreshDigestCollisionWith v.cache final
    (keygenStructuralTargetInput v.secretKey v.cache)
  (∀ (hvalid : TargetSum.Valid bot) (ev : BadEvent), (∀ i, ev ≠ .chain i) →
    Concrete.FreshLeafIndexBadEventOccurs final p e bot f (v.secretKey.chainStart e)
      (Concrete.CacheReplay.signWithEncoding final v.secretKey e f.randomness bot).authPath
      hvalid ev → collision) ∧
  (∀ (m' : Message) (rand : Randomness) (x : Encoding)
    (hx : TargetSum.decodeDigest (Concrete.CacheView.encodingHash final p e (m', rand)) = some x)
    (ev : BadEvent), ev ≠ .encoding →
    (∀ i, ev = .chain i → f.chainValue i ≠ Wots.signChain
      (Concrete.CacheView.chainStep final p e i) (bot i) (v.secretKey.chainStart e i)) →
    Concrete.SameLeafIndexBadEventOccurs final p e m' m x bot
      (Concrete.CacheReplay.signWithEncoding final v.secretKey e rand x) f
      (TargetSum.decodeDigest_eq_some_iff.mp hx).2 ev → collision)

/-! ## The bottom layer -/

/-- `BottomHonestTop` holds, if the bottom bad events are fresh structural collisions. -/
theorem bottomHonestTop (hstructural : BottomStructural) : BottomHonestTop := by
  intro r v s pk initial st mid hv hsigned hadmissible hfresh hsig e f m p b hmid hverify bot
    hbot hroot htop _
  have hold := trajectoryProgrammedGlobalChainKeygen_support_keyResult v hv
  have hfinal : v.cache ≤ r.2 := hmid.trans
    (Concrete.CacheReplay.randomOracle_cache_le _ mid (true, r.2) hverify)
  have hvalid := (TargetSum.decodeDigest_eq_some_iff.mp hbot).2
  obtain ⟨hfreshEvent, hsameEvent⟩ := hstructural v hv mid r.2 hmid e m f hverify bot hbot
  have hforgedRoot := hroot.trans (Concrete.CacheReplay.authenticationPath_climbs_to_root r.2
    v.secretKey e f.randomness bot).symm
  unfold forgedBottomRoot at hforgedRoot
  by_cases hreturned : ∃ m' t, (⟨.sign s.leafIndex m', some (.signature t)⟩ :
      (_ : RequestA) × Option AnswerA) ∈ r.1.2.1.2
  · -- A signed leaf index: one returned signature, honest in the final cache.
    obtain ⟨m', t, hmem⟩ := hreturned
    obtain ⟨hleaf, -, x, hx, hsignature⟩ := hsigned.2 s.leafIndex m' t hmem t rfl
    have hhonest : toSignature t = Concrete.CacheReplay.signWithEncoding r.2 v.secretKey e
        (toSignature t).randomness x := by
      rw [hsignature]
      exact Concrete.precomputedKeygen_support_consistent _
        (Concrete.oldKeygen_support_materializedPrecomputedKeygen v.keyResult hold) r.2 hfinal e
        _ x
    have hunique : ∀ m'' t'', (⟨.sign s.leafIndex m'', some (.signature t'')⟩ :
        (_ : RequestA) × Option AnswerA) ∈ r.1.2.1.2 → m'' = m' ∧ t'' = t := by
      intro m'' t'' hmem''
      have := eq_of_admissibleA hadmissible hmem'' hmem rfl rfl
      simp only [Sigma.mk.injEq, RequestA.sign.injEq, heq_eq_eq, Option.some.injEq,
        AnswerA.signature.injEq] at this
      exact ⟨this.1.2, this.2⟩
    have hbefore : ∀ i (d : Digit), d < x i →
        ¬ Released r.2 v.secretKey (releaseEntries r.1.2.1.2) (i, .inl e, d) := by
      intro i d hlt
      refine not_released_of_before r.2 v.secretKey _ s.leafIndex i d (belowEnd_of_lt hlt) ?_
      intro m'' t'' hmem'' x'' hx''
      obtain ⟨rfl, rfl⟩ := hunique m'' t'' hmem''
      cases Option.some.inj (hx''.symm.trans hx)
      exact hlt
    let w := Concrete.CacheReplay.signWithEncoding r.2 v.secretKey e (toSignature t).randomness x
    have hsignedRoot := hforgedRoot.trans
      ((Concrete.CacheReplay.authenticationPath_climbs_to_root r.2 v.secretKey e w.randomness
        x).trans (Concrete.CacheReplay.authenticationPath_climbs_to_root r.2 v.secretKey e
          f.randomness bot).symm).symm
    rw [← Concrete.CacheReplay.leafHash_recovered_signWithEncoding r.2 v.secretKey e
      w.randomness x] at hsignedRoot
    by_cases hsame : (toMessage m', (toSignature t).randomness) = (m, f.randomness)
    · -- The same encoding input: the forgery differs from the returned signature in a value or
      -- in the path, because it is fresh.
      have hx' := hx
      rw [hsame] at hx'
      have hxbot : x = bot := Option.some.inj (hx'.symm.trans hbot)
      subst hxbot
      have hstrong : w.chainValue ≠ f.chainValue ∨ w.authPath ≠ f.authPath := by
        by_contra hcon
        push Not at hcon
        have hw : toSignature t = toSignature s := hhonest.trans
          (signature_eq_of (congrArg Prod.snd hsame) hcon.1 hcon.2 htop.symm)
        have hts : t = s := by
          rw [← ofSignature_toSignature t, ← ofSignature_toSignature s, hleaf, hw]
        apply hfresh
        refine ⟨⟨.sign s.leafIndex m', some (.signature t)⟩, hmem, ?_, ?_⟩
        · change m' = r.1.2.1.1.message
          have hmessage := congrArg ofMessage (congrArg Prod.fst hsame)
          rwa [ofMessage_toMessage, show ofMessage m = r.1.2.1.1.message from
            ofMessage_toMessage _] at hmessage
        · rw [hsig, hts]
      rcases classify_sameLeafIndex_forgery (Concrete.CacheView.encodingHash r.2 p e)
          (fun chain => Concrete.CacheView.chainStep r.2 p e chain)
          (Concrete.CacheView.leafHash r.2 p e) (Concrete.CacheView.nodeAt r.2 p .bottom) e.val
          (toMessage m', w.randomness) (m, f.randomness) x x w.chainValue f.chainValue
          w.authPath f.authPath hx hbot hsignedRoot (Or.inr hstrong) with
        ⟨hne, -⟩ | ⟨i, hwitness⟩ | ⟨position, hposition⟩ | hleafCollision | ⟨level, hlevel⟩
      · exact absurd hsame hne
      · exact absurd hwitness.1 (lt_irrefl _)
      · exact Or.inr (Or.inr (hsameEvent (toMessage m') w.randomness x hx
          (.suffixCollision (TargetSum.enumerateSuffixPositions x _ position))
          (fun h => by cases h) (fun i h => by cases h) ⟨position, rfl, hposition⟩))
      · exact Or.inr (Or.inr (hsameEvent (toMessage m') w.randomness x hx .leaf
          (fun h => by cases h) (fun i h => by cases h) hleafCollision))
      · exact Or.inr (Or.inr (hsameEvent (toMessage m') w.randomness x hx (.merkle level)
          (fun h => by cases h) (fun i h => by cases h) hlevel))
    · -- Another encoding input: an encoding collision, a hidden value before the returned
      -- codeword, or a bad event.
      rcases classify_sameLeafIndex_forgery (Concrete.CacheView.encodingHash r.2 p e)
          (fun chain => Concrete.CacheView.chainStep r.2 p e chain)
          (Concrete.CacheView.leafHash r.2 p e) (Concrete.CacheView.nodeAt r.2 p .bottom) e.val
          (toMessage m', w.randomness) (m, f.randomness) x bot w.chainValue f.chainValue
          w.authPath f.authPath hx hbot hsignedRoot (Or.inl hsame) with
        ⟨hne, hdigest⟩ | ⟨i, hwitness⟩ | ⟨position, hposition⟩ | hleafCollision | ⟨level, hlevel⟩
      · obtain ⟨a, ha⟩ := Concrete.CacheView.encodingInput_cached_of_decode_some r.2 p e _ _ x hx
        obtain ⟨o, ho⟩ :=
          Concrete.CacheView.encodingInput_cached_of_decode_some r.2 p e _ _ bot hbot
        refine Or.inr (Or.inl ⟨m', t, hmem, hne, a, o, ha, ho, ?_⟩)
        rw [show w.randomness = (toSignature t).randomness from rfl] at hdigest
        simp only [Concrete.CacheView.encodingHash, Concrete.CacheView.digestAt, ha, ho]
          at hdigest
        exact hdigest
      · by_cases hvalue : f.chainValue i = Wots.signChain
            (Concrete.CacheView.chainStep r.2 p e i) (bot i) (v.secretKey.chainStart e i)
        · exact Or.inl ⟨i, belowEnd_of_lt hwitness.1,
            hvalue.trans (honestBottom_eq_table v hv r.2 hfinal e i _), hbefore i _ hwitness.1⟩
        · exact Or.inr (Or.inr (hsameEvent (toMessage m') w.randomness x hx (.chain i)
            (fun h => by cases h) (fun j h => by cases h; exact hvalue) hwitness))
      · exact Or.inr (Or.inr (hsameEvent (toMessage m') w.randomness x hx
          (.suffixCollision (TargetSum.enumerateSuffixPositions x _ position))
          (fun h => by cases h) (fun i h => by cases h) ⟨position, rfl, hposition⟩))
      · exact Or.inr (Or.inr (hsameEvent (toMessage m') w.randomness x hx .leaf
          (fun h => by cases h) (fun i h => by cases h) hleafCollision))
      · exact Or.inr (Or.inr (hsameEvent (toMessage m') w.randomness x hx (.merkle level)
          (fun h => by cases h) (fun i h => by cases h) hlevel))
  · -- A fresh leaf index: the fresh classification.
    obtain ⟨ev, hev⟩ := classify_freshLeafIndex_forgery_hidden
      (fun chain => Concrete.CacheView.chainStep r.2 p e chain)
      (Concrete.CacheView.leafHash r.2 p e) (Concrete.CacheView.nodeAt r.2 p .bottom) e.val
      bot hvalid f.chainValue (v.secretKey.chainStart e) f.authPath
      (Concrete.CacheReplay.signWithEncoding r.2 v.secretKey e f.randomness bot).authPath
      hforgedRoot
    cases ev with
    | chain i =>
        obtain ⟨hbelow, hvalue⟩ := hev
        refine Or.inl ⟨i, hbelow, hvalue.trans (honestBottom_eq_table v hv r.2 hfinal e i _), ?_⟩
        refine not_released_of_before r.2 v.secretKey _ s.leafIndex i _ hbelow ?_
        intro m' t hmem
        exact absurd ⟨m', t, hmem⟩ hreturned
    | _ => exact Or.inr (Or.inr (hfreshEvent hvalid _ (fun i h => by cases h) hev))

end LeanXmssStaged.CappedChain
