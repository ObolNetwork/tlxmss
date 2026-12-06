module

public import ThresholdLeanXmssDkg.Proofs.Dealer.DeliveredSwap

/-!
# The simulated ceremonies of the forger in the stream world

A ceremony through an implementation of its oracles is the ceremony with the roles through that
implementation (`simulateQ_ceremonyRequest`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E : Type}

section Through

variable {ι κ : Type} {hs : OracleSpec ι} {sp : OracleSpec κ} {n : Type → Type} [Monad n]
  [LawfulMonad n] (impl : QueryImpl sp n) (Ro : Roles hs (OracleComp sp))
  (hash : Hash C (OracleComp (unifSpec + hs))) (circuits : RowCircuits) (settings : Settings)
  (D : Coalition C) (ceremonies : ℕ)
  (program : ℕ → Tree → OracleComp (unifSpec + hs) (C.Party → PartyM hs C E RealSpec GenTree))
  (monitor : (C.Party → Option (Tsig.Keys C)) → Tree → (C.Party → Option GenTree) →
    OracleComp (unifSpec + hs) Bool)

/-- A ceremony through an implementation of its oracles is the ceremony with the roles through
that implementation. -/
private theorem simulateQ_ceremonyRequest {α : Type} (A : NetAdversary hs C E) (tree : Tree)
    (s : CeremonyState C A.State α) :
    simulateQ impl ((ceremonyRequest Ro hash circuits settings D ceremonies program monitor A
        tree).run s) =
      (ceremonyRequest (Ro.through impl) hash circuits settings D ceremonies program monitor A
        tree).run s := by
  simp only [ceremonyRequest, StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs
  · simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure, simulateQ_bind,
      simulateQ_pure, pure_bind, bind_assoc, ThresholdLeanXmss.Dkg.simulateQ_voteRound,
      ThresholdLeanXmss.Dkg.simulateQ_executePhase, Roles.through]
  · simp

end Through

section Forger

variable (circuits : RowCircuits) (settings : Settings) (D : Coalition C) (ceremonies : ℕ)

/-- The simulated ceremony of `forgerCeremonyRequest` on the roles `Ro`, the hash `hash` of the
emulated honest operators and the programs `program`. -/
def forgerCeremonyWith {m : Type → Type} [Monad m] (Ro : Roles (StreamWorld HashSpec C) m)
    (hash : Hash C (OracleComp (unifSpec + StreamWorld HashSpec C)))
    (program : ℕ → Tree → OracleComp (unifSpec + StreamWorld HashSpec C)
      (C.Party → PartyM (StreamWorld HashSpec C) C E RealSpec GenTree))
    (data : Dealt C) (A : NetAdversary (StreamWorld HashSpec C) C E) (tree : Tree) :
    StateT (CeremonyState C A.State Unit) m (C.Party → Option GenTree) := do
  let s ← get
  let kept ← ceremonyRequest Ro hash circuits settings D ceremonies program noBaseMonitor.tree A tree
  match data.tree tree with
  | some reference =>
      if s.held.kept.length < ceremonies then do
        let delivered := deliver D reference kept
        modify fun s' => { s' with held := ⟨s'.held.keys, (tree, delivered) :: s'.held.kept.tail⟩ }
        pure delivered
      else pure kept
  | none => pure kept

/-- A forger ceremony request uses the world's roles, emulated hash and operator programs. -/
theorem forgerCeremonyRequest_eq_with [Field E] [Algebra Bit E] (K : Constants C E)
    (w : ForgerWorld HashSpec C) (data : Dealt C)
    (seeds : C.Term → Seed) (keys : C.Party → Option (Tsig.Keys C))
    (A : NetAdversary (StreamWorld HashSpec C) C E) (tree : Tree) :
    forgerCeremonyRequest w D K circuits settings ceremonies data seeds keys A tree =
      forgerCeremonyWith circuits settings D ceremonies w.roles (w.emulatedHash D)
        (forgerParties w D K circuits settings data seeds keys) data A tree := rfl

variable {κ : Type} {sp : OracleSpec κ} {n : Type → Type} [Monad n] [LawfulMonad n]

/-- A simulated ceremony through an implementation of its oracles is the ceremony with the roles
through that implementation. -/
theorem simulateQ_forgerCeremonyWith (impl : QueryImpl sp n)
    (Ro : Roles (StreamWorld HashSpec C) (OracleComp sp))
    (hash : Hash C (OracleComp (unifSpec + StreamWorld HashSpec C)))
    (program : ℕ → Tree → OracleComp (unifSpec + StreamWorld HashSpec C)
      (C.Party → PartyM (StreamWorld HashSpec C) C E RealSpec GenTree))
    (data : Dealt C) (A : NetAdversary (StreamWorld HashSpec C) C E) (tree : Tree)
    (s : CeremonyState C A.State Unit) :
    simulateQ impl ((forgerCeremonyWith circuits settings D ceremonies Ro hash program data A
        tree).run s) =
      (forgerCeremonyWith circuits settings D ceremonies (Ro.through impl) hash program data A
        tree).run s := by
  simp only [forgerCeremonyWith, StateT.run_bind, StateT.run_get, pure_bind, simulateQ_bind,
    ← simulateQ_ceremonyRequest]
  refine bind_congr fun z => ?_
  rcases data.tree tree with _ | reference
  · simp
  · split_ifs <;> simp

end Forger

section Roles

variable (C)

/-- Separate copies of the stream oracles serve the adversary and the emulated honest
operators. -/
abbrev RoleSpec := (unifSpec + StreamWorld HashSpec C) + (unifSpec + StreamWorld HashSpec C)

/-- **Universal roles** assign adversary calls to the first stream oracle and honest calls to
the second. -/
def univRoles : Roles (StreamWorld HashSpec C) (OracleComp (RoleSpec C)) :=
  ⟨fun oa => simulateQ (fun t => liftM ((RoleSpec C).query (.inl t))) oa,
    fun oa => simulateQ (fun t => liftM ((RoleSpec C).query (.inr t))) oa⟩

variable {C}

private theorem univRoles_through {m : Type → Type} [Monad m] [LawfulMonad m]
    (adversary honest : QueryImpl (unifSpec + StreamWorld HashSpec C) m) :
    (univRoles C).through (adversary + honest) =
      ⟨fun oa => simulateQ adversary oa, fun oa => simulateQ honest oa⟩ := by
  simp only [Roles.through, univRoles]
  congr 1
  · funext β oa
    exact QueryImpl.simulateQ_simulateQ_eq_of_apply
      (fun t => QueryImpl.simulateQ_add_query_left _ _ t) oa
  · funext β oa
    exact QueryImpl.simulateQ_simulateQ_eq_of_apply
      (fun t => QueryImpl.simulateQ_add_query_right _ _ t) oa

/-- The roles of a world of the forger are the universal roles through its two calls. -/
theorem univRoles_through_roles (w : ForgerWorld HashSpec C) :
    (univRoles C).through (w.streamCall true + w.streamCall false) = w.roles :=
  univRoles_through _ _

/-- The public roles are the universal roles through the stream world. -/
theorem univRoles_through_public :
    (univRoles C).through (QueryImpl.ofLift (unifSpec + StreamWorld HashSpec C)
        (OracleComp (unifSpec + StreamWorld HashSpec C)) +
      QueryImpl.ofLift (unifSpec + StreamWorld HashSpec C)
        (OracleComp (unifSpec + StreamWorld HashSpec C))) = publicRoles := by
  rw [univRoles_through]
  simp only [simulateQ_ofLift_eq_self]
  rfl

end Roles

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing
