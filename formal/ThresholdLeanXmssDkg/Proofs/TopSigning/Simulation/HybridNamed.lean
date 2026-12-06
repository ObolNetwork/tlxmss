module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Simulation.HybridTop

/-!
# The hash calls of the signing scheme by hidden name

`deriveNamedImpl enc` writes a computation of the world with hidden calls as a computation of the
byte world, with a hidden call `x` as the byte call at `enc x`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Mpc

open OracleComp OracleSpec
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)

attribute [local instance] Classical.propDecidable

variable {X : Type} [DecidableEq X]

/-- Interpret each hidden call as a byte query at its encoded input. -/
def deriveNamedImpl (enc : X → HashInput) :
    QueryImpl (DeriveSpec X) (OracleComp (unifSpec + HashSpec)) := fun t =>
  match t with
  | .inl t => query (spec := unifSpec + HashSpec) t
  | .inr x => query (spec := unifSpec + HashSpec) (.inr (enc x))

/-- The calls of the byte world in the world with hidden calls. -/
def liftDerive : QueryImpl (unifSpec + HashSpec) (OracleComp (DeriveSpec X)) := fun t =>
  query (spec := DeriveSpec X) (.inl t)

omit [DecidableEq X] in
/-- The run of the world with hidden calls written in the byte world is the real world. -/
theorem simulateQ_romImpl_deriveNamedImpl (enc : X → HashInput) {α : Type}
    (oa : OracleComp (DeriveSpec X) α) :
    simulateQ HashSpec.romImpl (simulateQ (deriveNamedImpl enc) oa) =
      simulateQ (deriveRealImpl enc) oa :=
  QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => by
    rcases t with t | x
    · simp [deriveNamedImpl, deriveRealImpl]
    · simp [deriveNamedImpl, deriveRealImpl]) oa

omit [DecidableEq X] in
private theorem simulateQ_deriveNamedImpl_liftDerive (enc : X → HashInput) {α : Type}
    (oa : OracleComp (unifSpec + HashSpec) α) :
    simulateQ (deriveNamedImpl enc) (simulateQ (liftDerive (X := X)) oa) = oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih => simp [liftDerive, deriveNamedImpl, ih]

end ThresholdLeanXmss.Mpc

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.Hash.Keccak (digestEquiv Lanes2)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

variable {C : Committee} (D : Coalition C) (u : {n : KeyName C // Hidden D n} → Seed)

/-- The hidden name of a placeholder key. -/
@[irreducible] def topPlaceName (k : Seed) : Option {n : KeyName C // Hidden D n} :=
  if h : ∃ n, u n = k then some h.choose else none

/-- The map of the keys that puts `privVal v n` at the placeholder `u n` of each hidden name. -/
def topPlaceMap (v : SeedPriv C) (k : Seed) : Seed :=
  match topPlaceName D u k with
  | some n => privVal v n.1
  | none => k

/-- The bytes of the hidden call at the cell `q` under the key of the hidden name `n`. -/
def hiddenBytes (n : {n : KeyName C // Hidden D n}) (q : KeyCell C) :
    OracleComp (DeriveSpec (TopX C D)) (Vector UInt8 32) :=
  digestEquiv <$> query (spec := DeriveSpec (TopX C D)) (.inr (n, q))

/-- **Hashing by hidden name** sends PRF and mask calls under placeholder keys to their named
cells. -/
def namedTsig : Tsig.Hash C (OracleComp (DeriveSpec (TopX C D))) :=
  let base := Reduction.MapMonad.mapHash (simulateQ (liftDerive (X := TopX C D))) (Tsig.romHash C)
  { base with
    prf := fun seed x => match topPlaceName D u seed with
      | some n => (fun value => Lanes2.read ⟨value.toArray⟩ 0) <$> hiddenBytes D n (.inl x)
      | none => base.prf seed x
    mask := fun key x message J => match topPlaceName D u key with
      | some n => (fun value => Lanes2.read ⟨value.toArray⟩ 0) <$>
          hiddenBytes D n (.inr (x, message, J))
      | none => base.mask key x message J }

variable (v : SeedPriv C)

private theorem simulateQ_namedTsig_prf (seed : Seed) (x : Tsig.Point) :
    simulateQ (deriveNamedImpl (topEnc D v)) ((namedTsig D u).prf seed x) =
      (Tsig.romHash C).prf (topPlaceMap D u v seed) x := by
  cases h : topPlaceName D u seed with
  | none =>
    have e : (namedTsig D u).prf seed x =
        simulateQ (liftDerive (X := TopX C D)) ((Tsig.romHash C).prf seed x) := by
      simp only [namedTsig, h]
      rfl
    have e2 : topPlaceMap D u v seed = seed := by
      unfold topPlaceMap
      rw [h]
    rw [e, e2, simulateQ_deriveNamedImpl_liftDerive]
  | some n =>
    have e : (namedTsig D u).prf seed x =
        (fun value => Lanes2.read ⟨value.toArray⟩ 0) <$> hiddenBytes D n (.inl x) := by
      simp only [namedTsig, h]
    have e2 : topPlaceMap D u v seed = privVal v n.1 := by
      unfold topPlaceMap
      rw [h]
    rw [e, e2]
    rfl

private theorem simulateQ_namedTsig_mask (key : Seed) (x : Tsig.Point) (message : Message) (J : C.Quorum) :
    simulateQ (deriveNamedImpl (topEnc D v)) ((namedTsig D u).mask key x message J) =
      (Tsig.romHash C).mask (topPlaceMap D u v key) x message J := by
  cases h : topPlaceName D u key with
  | none =>
    have e : (namedTsig D u).mask key x message J =
        simulateQ (liftDerive (X := TopX C D)) ((Tsig.romHash C).mask key x message J) := by
      simp only [namedTsig, h]
      rfl
    have e2 : topPlaceMap D u v key = key := by
      unfold topPlaceMap
      rw [h]
    rw [e, e2, simulateQ_deriveNamedImpl_liftDerive]
  | some n =>
    have e : (namedTsig D u).mask key x message J =
        (fun value => Lanes2.read ⟨value.toArray⟩ 0) <$> hiddenBytes D n (.inr (x, message, J)) := by
      simp only [namedTsig, h]
    have e2 : topPlaceMap D u v key = privVal v n.1 := by
      unfold topPlaceMap
      rw [h]
    rw [e, e2]
    rfl

/-- Under the private values `v`, the hash calls by hidden name are `Tsig.romHash C` with the key
`privVal v n` in the place of each placeholder `u n`. -/
theorem mapHash_namedTsig :
    Reduction.MapMonad.mapHash (simulateQ (deriveNamedImpl (topEnc D v))) (namedTsig D u) =
      relabelTsig (topPlaceMap D u v) (Tsig.romHash C) := by
  have ext : ∀ {m : Type → Type} (h₁ h₂ : Tsig.Hash C m), h₁.lanes = h₂.lanes → h₁.prf = h₂.prf →
      h₁.mask = h₂.mask → h₁ = h₂ := by
    rintro m ⟨⟩ ⟨⟩ hl hp hm
    cases hl
    cases hp
    cases hm
    rfl
  refine ext _ _ (funext fun input => ?_) (funext fun seed => funext fun x => ?_)
    (funext fun key => funext fun x => funext fun message => funext fun J => ?_)
  · exact simulateQ_deriveNamedImpl_liftDerive _ _
  · exact simulateQ_namedTsig_prf D u v seed x
  · exact simulateQ_namedTsig_mask D u v key x message J

end ThresholdLeanXmss.Dkg.TreeGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss

variable {C : Committee} {m : Type → Type} [Monad m] (σ : Seed → Seed) (hash : Tsig.Hash C m)

/-- Building a top tree with relabelled hash keys equals building it on relabelled term seeds.
-/
theorem topTree_relabelTsig (publicParam : PublicParam) (seeds : C.Term → Seed) :
    Tsig.topTree (relabelTsig σ hash) publicParam seeds =
      Tsig.topTree hash publicParam (fun T => σ (seeds T)) := rfl

/-- Building a bottom tree with relabelled hash keys equals building it on relabelled term
seeds. -/
theorem bottomTree_relabelTsig (publicParam : PublicParam) (seeds : C.Term → Seed) (top : Tsig.TopTree)
    (b : Fin (2 ^ Constants.LAYER_HEIGHT)) :
    Tsig.bottomTree (relabelTsig σ hash) publicParam seeds top b =
      Tsig.bottomTree hash publicParam (fun T => σ (seeds T)) top b := rfl

end ThresholdLeanXmss.Dkg.TreeGeneration
