module

public import ThresholdLeanXmssDkg.Proofs.Mpc.HiddenKeys.KeyHitNamed
public import ThresholdLeanXmssDkg.Proofs.Mpc.HiddenKeys.KeyHitRelabel
public import ThresholdLeanXmssDkg.Proofs.Mpc.ByteOracle.Naturality

/-!
# The hash calls by name

The hash calls of the honest operators on placeholder keys, with each call under the placeholder `p
n` of a name `n` of `names` as a call by name (`namedHash`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.Hash.Keccak (digestEquiv Lanes2)
open EthLib.Base (listEquivByteArray)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

variable {C : Committee} {Q : Type} {E : Type}

/-- **Keyed byte cell index**. The index specifies a PRF point or a mask input. -/
abbrev KeyCell (C : Committee) := Tsig.Point ⊕ (Tsig.Point × Message × C.Quorum)

/-- The byte cell of a PRF call or of a mask call under the key `k`. -/
def keyCell (k : Seed) : KeyCell C → HashInput
  | .inl x => listEquivByteArray.symm (Tsig.prfInput k x)
  | .inr (x, message, J) => listEquivByteArray.symm (Tsig.maskInput k x message J)

/-- Under the committee size bound, PRF and mask inputs have distinct tags and uniquely
determine their key and index. -/
theorem cellTags_keyCell (hn : C.n ≤ 32) : CellTags (C := C) (keyCell (C := C)) where
  inj k q k' q' h := by
    rcases q with x | ⟨x, message, J⟩ <;> rcases q' with x' | ⟨x', message', J'⟩
    · obtain ⟨rfl, rfl⟩ := Tprf.layout.prf_injective (listEquivByteArray.symm.injective h)
      exact ⟨rfl, rfl⟩
    · change Tsig.tag "thlxmss-prf" ++ k.bytes.toList ++ x.encode.bytes.toList =
        Tsig.tag "thlxmss-mask" ++ k'.bytes.toList ++ x'.encode.bytes.toList ++
          message'.bytes.toList ++ Tsig.quorumBytes J' at h
      simp only [List.append_assoc] at h
      exact (tag_append_ne (by decide) (by decide) (k := 8) (by decide) (by decide +kernel) _ _
        h).elim
    · change Tsig.tag "thlxmss-mask" ++ k.bytes.toList ++ x.encode.bytes.toList ++
          message.bytes.toList ++ Tsig.quorumBytes J =
        Tsig.tag "thlxmss-prf" ++ k'.bytes.toList ++ x'.encode.bytes.toList at h
      simp only [List.append_assoc] at h
      exact (tag_append_ne (by decide) (by decide) (k := 8) (by decide) (by decide +kernel) _ _
        h).elim
    · change Tsig.tag "thlxmss-mask" ++ k.bytes.toList ++ x.encode.bytes.toList ++
          message.bytes.toList ++ Tsig.quorumBytes J =
        Tsig.tag "thlxmss-mask" ++ k'.bytes.toList ++ x'.encode.bytes.toList ++
          message'.bytes.toList ++ Tsig.quorumBytes J' at h
      simp only [List.append_assoc] at h
      have h1 := List.append_cancel_left h
      obtain ⟨hk, h2⟩ := List.append_inj h1 (by simp)
      obtain ⟨hx, h3⟩ := List.append_inj h2 (by simp)
      obtain ⟨hm, hJ⟩ := List.append_inj h3 (by simp)
      obtain rfl := Hash.Keccak.Lanes4.bytes_injective (Vector.toList_inj.mp hk)
      obtain rfl := Tprf.layout.encode_injective
        (Hash.Keccak.Lanes2.bytes_injective (Vector.toList_inj.mp hx))
      obtain rfl := Hash.Keccak.Lanes4.bytes_injective (Vector.toList_inj.mp hm)
      obtain rfl := quorumBytes_injective hn hJ
      exact ⟨rfl, rfl⟩
  ne_stream k q k' := by
    rcases q with x | ⟨x, message, J⟩
    · exact prfInput_ne_streamKeyInput k x k'
    · exact maskInput_ne_streamKeyInput k x message J k'

/-- The calls of the world with the stream oracle, in the world with the calls by name. -/
def liftNamed : QueryImpl (unifSpec + StreamWorld HashSpec C) (OracleComp (NamedWorld C Q)) :=
  fun t => match t with
  | .inl n => query (spec := NamedWorld C Q) (.inl n)
  | .inr t => query (spec := NamedWorld C Q) (.inr (.inl t))

/-- Interpreting a lifted ordinary computation under any table recovers the original
computation. -/
theorem simulateQ_namedImpl_liftNamed (cell : Seed → Q → HashInput) (v : KeyName C → Seed)
    {α : Type} (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α) :
    simulateQ (namedImpl cell v) (simulateQ (liftNamed (C := C) (Q := Q)) oa) = oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rcases t with n | t <;>
      simp [liftNamed, namedImpl, ih]

/-- The call by name at the cell `o` keyed by the key of `n`. -/
def namedBytes (n : KeyName C) (o : Option Q) : OracleComp (NamedWorld C Q) (Vector UInt8 32) :=
  digestEquiv <$> query (spec := NamedWorld C Q) (.inr (.inr (.inr (n, o))))

/-- The name of a placeholder key. -/
def placeName (p : KeyName C → Seed) (names : Finset (KeyName C)) (k : Seed) :
    Option (KeyName C) :=
  if h : ∃ n ∈ names, p n = k then some (Classical.choose h) else none

/-- The map of the keys that puts `v n` at the placeholder `p n` of each name of `names`. -/
def placeMap (p v : KeyName C → Seed) (names : Finset (KeyName C)) (k : Seed) : Seed :=
  match placeName p names k with
  | some n => v n
  | none => k

/-- An injective placeholder table recovers the listed name from its placeholder. -/
theorem placeName_p {p : KeyName C → Seed} {names : Finset (KeyName C)}
    (hp : ∀ n ∈ names, ∀ n' ∈ names, p n = p n' → n = n') {n : KeyName C} (hn : n ∈ names) :
    placeName p names (p n) = some n := by
  have hk : ∃ m ∈ names, p m = p n := ⟨n, hn, rfl⟩
  unfold placeName
  rw [dite_eq_left hk]
  obtain ⟨hm, e⟩ := Classical.choose_spec hk
  exact congrArg some (hp _ hm n hn e)

variable (aes : Aes) (D : Coalition C) (p : KeyName C → Seed) (names : Finset (KeyName C))

/-- **Hash by name**. For a listed placeholder, each PRF, mask or stream query uses the
corresponding name. -/
def namedHash : Hash C (OracleComp (NamedWorld C (KeyCell C))) :=
  let base := mapDkgHash (simulateQ (liftNamed (C := C) (Q := KeyCell C)))
    (hiddenHash (romHash C aes) D)
  { base with
    prf := fun seed x => match placeName p names seed with
      | some n => (fun value => Lanes2.read ⟨value.toArray⟩ 0) <$> namedBytes n (some (.inl x))
      | none => base.prf seed x
    mask := fun key x message J => match placeName p names key with
      | some n => (fun value => Lanes2.read ⟨value.toArray⟩ 0) <$>
          namedBytes n (some (.inr (x, message, J)))
      | none => base.mask key x message J
    stream := fun name key ρ idx position => match placeName p names key with
      | some n =>
        if Hidden D name then
          query (spec := NamedWorld C (KeyCell C)) (.inr (.inr (.inl (name, n, ρ, idx, position))))
        else
          (fun value => aes.eval (keyOfDigest (Lanes2.read ⟨value.toArray⟩ 0)) (ρ, idx, position)) <$>
            namedBytes n none
      | none => base.stream name key ρ idx position }

/-- With the table `v`, the hash calls by name are the hidden hash calls on the keys after the map
`p n ↦ v n`. -/
theorem mapDkgHash_namedHash (v : KeyName C → Seed) :
    mapDkgHash (simulateQ (namedImpl keyCell v)) (namedHash aes D p names) =
      relabelHash (placeMap p v names) (hiddenHash (romHash C aes) D) := by
  have hlift := fun {α : Type} (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α) =>
    simulateQ_namedImpl_liftNamed (C := C) (Q := KeyCell C) keyCell v oa
  have hprf : ∀ seed x, simulateQ (namedImpl keyCell v) ((namedHash aes D p names).prf seed x) =
      (hiddenHash (romHash C aes) D).prf (placeMap p v names seed) x := by
    intro seed x
    cases h : placeName p names seed with
    | none =>
      simp only [namedHash, mapDkgHash, placeMap, h, hlift]
    | some n =>
      simp only [namedHash, placeMap, h, namedBytes, simulateQ_map]
      rfl
  have hmask : ∀ key x message J, simulateQ (namedImpl keyCell v)
      ((namedHash aes D p names).mask key x message J) =
      (hiddenHash (romHash C aes) D).mask (placeMap p v names key) x message J := by
    intro key x message J
    cases h : placeName p names key with
    | none =>
      simp only [namedHash, mapDkgHash, placeMap, h, hlift]
    | some n =>
      simp only [namedHash, placeMap, h, namedBytes, simulateQ_map]
      rfl
  have hstream : ∀ name key ρ idx position, simulateQ (namedImpl keyCell v)
      ((namedHash aes D p names).stream name key ρ idx position) =
      (hiddenHash (romHash C aes) D).stream name (placeMap p v names key) ρ idx position := by
    intro name key ρ idx position
    cases h : placeName p names key with
    | none =>
      simp only [namedHash, mapDkgHash, placeMap, h, hlift]
    | some n =>
      by_cases hd : Hidden D name
      · simp only [namedHash, placeMap, h, hd, ite_true, hiddenHash]
        rfl
      · simp only [namedHash, placeMap, h, hd, ite_false, namedBytes, simulateQ_map, hiddenHash]
        rfl
  simp only [mapDkgHash, relabelHash, hprf, hmask, hstream]
  simp only [namedHash, mapDkgHash, hlift]

section Parties

variable [Field E] [Algebra Bit E] (K : Constants C E) (F : MpcFamily C) (mode : ReshareMode)
  (v : KeyName C → Seed)

/-- The honest programs on the placeholder keys with the hash calls by name, under the table `v`,
are the honest programs on the keys after the map `p n ↦ v n`. -/
theorem localParties_namedHash (keys : C.Party → Option (Tsig.Keys C)) :
    (fun session tree => mapParties (namedImpl keyCell v) <$> simulateQ (namedImpl keyCell v)
        (localSessionParties (fun session i => sessionParty F (namedHash aes D p names) K mode
          session i (keys i)) session tree)) =
      localSessionParties fun session i => sessionParty F (hiddenHash (romHash C aes) D) K mode session i ((keys i).map (relabelKeys (placeMap p v names))) := by
  rw [localSessionParties_sessionParty, mapDkgHash_namedHash]
  congr 1
  funext session i tree
  exact (sessionParty_relabel _ _ _ _ _ _ _ _ _).symm

end Parties

end ThresholdLeanXmss.Mpc
