module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Games
public import ThresholdLeanXmssDkg.Proofs.Mpc.Transport

/-!
# Emulation and invariants of instruction sequences

Instruction contracts compose along a program prefix. Their errors add for both the relation
between runs and an invariant of the real run.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open ThresholdLeanXmss.Mpc (Transports)
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.SufCma (runIn)
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {P : Type}

/-! ## The induction on the list -/

/-- The induction on the list, for each claim `Claim s pre p ε` of a program `p` after the
executed prefix `pre` at the symbolic state `s`. The rule of the empty program, the sequence rule
and one contract for each allowed instruction give the claim of each program that is allowed from
`s`, with the sum of the measures of its instructions. -/
private theorem Program.claim_of_rules {M : Type} [AddMonoid M]
    (Claim : Sym → Program P → Program P → M → Prop) (f : Sym → Instr P → M)
    (good : Instr P → Prop) (nil : ∀ s pre, Claim s pre [] 0)
    (seq : ∀ s s' pre i p ε ε', i.next s = some s' → Claim s pre [i] ε →
      Claim s' (pre ++ [i]) p ε' → Claim s pre (i :: p) (ε + ε'))
    (contract : ∀ s s' pre i, good i → i.next s = some s' → Claim s pre [i] (f s i)) :
    ∀ (p : Program P) (s : Sym) (pre : Program P), (∀ i ∈ p, good i) →
      (Program.symFrom s p).isSome → Claim s pre p (Program.sumFrom f s p) := by
  intro p
  induction p with
  | nil => intro s pre _ _; exact nil s pre
  | cons i p ih =>
    intro s pre hg h
    cases hn : i.next s with
    | none => simp [Program.symFrom, hn] at h
    | some s' =>
      have h' : (Program.symFrom s' p).isSome := by simpa [Program.symFrom, hn] using h
      have step := seq s s' pre i p _ _ hn (contract s s' pre i (hg i List.mem_cons_self) hn)
        (ih s' (pre ++ [i]) (fun j hj => hg j (List.mem_cons_of_mem i hj)) h')
      simpa [Program.sumFrom, hn] using step

/-! ## A phase from a cut -/

/-- **Cut**. Between instructions, a cut records the adversary state, each surviving honest
operator's state and the oracle world. -/
abbrev Cut (C : Committee) (P W σ : Type) := (σ × (C.Party → Option (ExecState C P))) × W

/-- **Phase**. Each surviving honest operator runs the program from the cut for at most the
round budget. -/
def phase {W : Type} (Ro : Roles hs (StateT W ProbComp)) (D : Coalition C)
    (net : NetAdversary hs C E) (fuel : ℕ) (x : ExecM hs C E P Unit) (c : Cut C P W net.State) :
    ProbComp (Cut C P W net.State) :=
  (executePhase Ro D net fuel c.1.1 fun i => match c.1.2 i with
    | some s => x.runFrom s
    | none => failure).run c.2

/-- A public step calls `H` only at the lane inputs `ok`. -/
def Instr.Admissible (ok : Array UInt64 → Prop) : Instr P → Prop
  | .public step => ∀ pub, IsQueryBound (step pub) () (fun input _ => ok input) (fun _ b => b)
  | _ => True

/-- At each public state, an admissible public step queries only allowed lane inputs. -/
theorem Instr.Admissible.publicQueries {ok : Array UInt64 → Prop}
    {step : P → OracleComp PublicSpec (Option P)} (h : (Instr.public step).Admissible ok) (pub : P) :
    AllQueriesSatisfy (step pub) ok :=
  (allQueriesSatisfy_def _ _).mpr (h pub)

section Generic

variable (hash : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E] (K : Constants C E)
  (mode : ReshareMode)

/-! ## The interface of the relation between the two runs -/

/-- **Frame**. It fixes the program, emulation, oracle world, coalition and admitted
adversaries. Its relation compares cuts after prefixes of that same program. -/
structure Frame (hs : OracleSpec ι) (C : Committee) (E P : Type) where
  W : Type
  roles : Roles hs (StateT W ProbComp)
  D : Coalition C
  program : Program P
  em : Emulation C
  start : Sym
  Admits : NetAdversary hs C E → Prop
  ok : Array UInt64 → Prop
  Rel : (σ : Type) → Program P → Cut C P W σ → Cut C P W σ → Prop

/-- **Emulation of a prefix segment**. From related cuts at the start of the segment, its real
and emulated phases transport the relation with error at most `ε`. -/
def Frame.Emulates (F : Frame hs C E P) (s : Sym) (pre p : Program P) (ε : ℝ≥0∞) : Prop :=
  pre ++ p <+: F.program → Program.symFrom F.start pre = some s →
    ∀ (net : NetAdversary hs C E), F.Admits net →
      ∀ (cL cR : Cut C P F.W net.State), F.Rel net.State pre cL cR →
        ∀ fuel, p.rounds mode s ≤ fuel →
          Transports ε (F.Rel net.State (pre ++ p))
            (phase F.roles F.D net fuel (p.run hash K mode) cL)
            (phase F.roles F.D net fuel (p.emulate hash K mode F.em) cR)

/-- The rule of the empty program. -/
def Frame.NilRule (F : Frame hs C E P) : Prop := ∀ s pre, F.Emulates hash K mode s pre [] 0

/-- The sequence rule. The claims of an allowed instruction and of the rest give the claim of the
list, and the errors add. -/
def Frame.SeqRule (F : Frame hs C E P) : Prop :=
  ∀ s s' pre i p ε ε', i.next s = some s' → F.Emulates hash K mode s pre [i] ε →
    F.Emulates hash K mode s' (pre ++ [i]) p ε' → F.Emulates hash K mode s pre (i :: p) (ε + ε')

/-- **Instruction contract**. An allowed instruction transports the relation after each eligible
prefix with the specified error. -/
def Frame.Contract (F : Frame hs C E P) (err : Sym → Instr P → ℝ≥0∞) (i : Instr P) : Prop :=
  ∀ s s' pre, i.Admissible F.ok → i.next s = some s' → F.Emulates hash K mode s pre [i] (err s i)

/-- The generic emulation theorem. The two rules and the contract of each instruction give the
emulation claim of each program that is allowed from a symbolic state, with the sum of the errors
of its instructions. -/
theorem Frame.emulates_of_contracts (F : Frame hs C E P) (err : Sym → Instr P → ℝ≥0∞)
    (nil : F.NilRule hash K mode) (seq : F.SeqRule hash K mode)
    (contracts : ∀ i, F.Contract hash K mode err i) (p : Program P) (s : Sym) (pre : Program P)
    (admissible : ∀ i ∈ p, i.Admissible F.ok) (allowed : (Program.symFrom s p).isSome) :
    F.Emulates hash K mode s pre p (Program.sumFrom err s p) :=
  Program.claim_of_rules (F.Emulates hash K mode) err (fun i => i.Admissible F.ok) nil seq
    (fun s s' pre i hi hn => contracts i s s' pre hi hn) p s pre admissible allowed

/-! ## The interface of an invariant of one run -/

/-- **Invariant frame**. It fixes the oracle world, coalition, initial symbolic state,
adversaries and allowed public inputs for an invariant of real program prefixes. -/
structure Invariant (hs : OracleSpec ι) (C : Committee) (E P : Type) where
  W : Type
  roles : Roles hs (StateT W ProbComp)
  D : Coalition C
  program : Program P
  start : Sym
  Admits : NetAdversary hs C E → Prop
  ok : Array UInt64 → Prop
  Inv : (σ : Type) → Program P → Cut C P W σ → Prop

/-- The claim of `p` after the prefix `pre`. From each cut with the invariant, the phase of the
real run loses the invariant with probability at most `ε`. -/
def Invariant.Keeps (V : Invariant hs C E P) (s : Sym) (pre p : Program P) (ε : ℝ≥0∞) : Prop :=
  pre ++ p <+: V.program → Program.symFrom V.start pre = some s →
    ∀ (net : NetAdversary hs C E), V.Admits net →
      ∀ (c : Cut C P V.W net.State), V.Inv net.State pre c →
        ∀ fuel, p.rounds mode s ≤ fuel →
          Pr{let c' ← phase V.roles V.D net fuel (p.run hash K mode) c}[
            ¬ V.Inv net.State (pre ++ p) c'] ≤ ε

/-- The rule of the empty program for an invariant. -/
def Invariant.NilRule (V : Invariant hs C E P) : Prop := ∀ s pre, V.Keeps hash K mode s pre [] 0

/-- The sequence rule for an invariant. -/
def Invariant.SeqRule (V : Invariant hs C E P) : Prop :=
  ∀ s s' pre i p ε ε', i.next s = some s' → V.Keeps hash K mode s pre [i] ε →
    V.Keeps hash K mode s' (pre ++ [i]) p ε' → V.Keeps hash K mode s pre (i :: p) (ε + ε')

/-- **Invariant contract**. An allowed instruction preserves the real-run invariant up to its
specified error. -/
def Invariant.Contract (V : Invariant hs C E P) (err : Sym → Instr P → ℝ≥0∞) (i : Instr P) :
    Prop :=
  ∀ s s' pre, i.Admissible V.ok → i.next s = some s' → V.Keeps hash K mode s pre [i] (err s i)

/-- The generic theorem for an invariant of the real run. With the invariant "each operator that
has a state has the clear values" it is the generic correctness theorem. With the invariant "each
operator has a state with the clear values", the empty coalition and the adversary that sends
nothing, it is the generic completeness theorem. -/
theorem Invariant.keeps_of_contracts (V : Invariant hs C E P) (err : Sym → Instr P → ℝ≥0∞)
    (nil : V.NilRule hash K mode) (seq : V.SeqRule hash K mode)
    (contracts : ∀ i, V.Contract hash K mode err i) (p : Program P) (s : Sym) (pre : Program P)
    (admissible : ∀ i ∈ p, i.Admissible V.ok) (allowed : (Program.symFrom s p).isSome) :
    V.Keeps hash K mode s pre p (Program.sumFrom err s p) :=
  Program.claim_of_rules (V.Keeps hash K mode) err (fun i => i.Admissible V.ok) nil seq
    (fun s s' pre i hi hn => contracts i s s' pre hi hn) p s pre admissible allowed

end Generic

/-! ## The closed claims -/

section Consistent

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] (K : Constants C E)

variable (E) in
/-- **Instruction abort error**. Only the check can charge for a coin failure or a forbidden
final challenge in an honest run. -/
def Instr.abortError (s : Sym) : Instr P → ℝ≥0∞
  | .check => ENNReal.ofReal (coinFailure (E := E) (halvings s.tupleBits) + 2 / Fintype.card E)
  | _ => 0

variable (E) in
/-- The fixed abort error of an honest run of a program from a trusted setup. -/
def Program.abortError (p : Program P) : ℝ≥0∞ :=
  Program.sumFrom (fun s i => i.abortError E s) Sym.start p

end Consistent

end ThresholdLeanXmss.Mpc
