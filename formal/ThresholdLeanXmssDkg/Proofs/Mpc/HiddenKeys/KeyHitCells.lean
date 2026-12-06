module

public import ThresholdLeanXmssDkg.Proofs.Mpc.HiddenKeys.KeyHitHash
public import ThresholdLeanXmssDkg.Proofs.Mpc.CopyQueries.CopyManySeed
public import ThresholdLeanXmssDkg.Proofs.Mpc.HiddenKeys.KeyBadGame

/-!
# The keyed cells that the first phase answers

A computation with no stream call and at most `n` byte calls at keyed cells answers the keyed cells
of at most `n` more keys in the byte world (`keyedCellsBound_run`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Base (listEquivByteArray)
open EthLib.Cryptography.Hash.Keccak (lanesBytes)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

variable {C : Committee} {Q : Type} {E : Type} (aes : Aes)

/-- **Keyed cell input**. The byte input encodes a cell under some key. -/
def KeyedCellInput (cell : Seed → Q → HashInput) (b : HashInput) : Prop :=
  ∃ k o, b = cellOf (C := C) cell k o

/-- **Answered keyed cells**. All cached keyed cells use keys from a set of size at most `k`. -/
def KeyedCellsBound (cell : Seed → Q → HashInput) (cache : HashSpec.QueryCache) (k : ℕ) : Prop :=
  ∃ S : Finset Seed, S.card ≤ k ∧ ∀ key o, cache (cellOf (C := C) cell key o) ≠ none → key ∈ S

/-- A bound on the answered keyed cells holds for each larger count. -/
private theorem KeyedCellsBound.mono {cell : Seed → Q → HashInput} {cache : HashSpec.QueryCache}
    {k l : ℕ} (h : KeyedCellsBound (C := C) cell cache k) (hkl : k ≤ l) :
    KeyedCellsBound (C := C) cell cache l := by
  obtain ⟨S, hS, hc⟩ := h
  exact ⟨S, hS.trans hkl, hc⟩

/-- Without stream calls, each counted byte call can add at most one key to the set with
answered keyed cells. -/
private theorem keyedCellsBound_run {cell : Seed → Q → HashInput} (hc : CellTags (C := C) cell) {α : Type}
    (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α) :
    ∀ n : ℕ, Reach NoStreamQuery (fun _ => True) oa →
      IsQueryBoundP oa (WorldCounted (hs := HashSpec) (C := C) (KeyedCellInput (C := C) cell)) n →
      ∀ (s : KeyState C) (k : ℕ), KeyedCellsBound (C := C) cell s.hash k →
        ∀ z ∈ support ((simulateQ (byteKeyImpl aes) oa).run s),
          KeyedCellsBound (C := C) cell z.2.hash (k + n) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro n _ _ s k hs z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hs.mono (Nat.le_add_right k n)
  | query_bind t cont ih =>
    intro n hr hn s k hs z hz
    obtain ⟨ht, hk⟩ : NoStreamQuery t ∧ ∀ u, Reach NoStreamQuery (fun _ => True) (cont u) := hr
    rw [isQueryBoundP_query_bind_iff] at hn
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_bind, support_bind, Set.mem_iUnion, exists_prop] at hz
    obtain ⟨z1, hz1, hz⟩ := hz
    rcases t with m | x | x
    · have hs1 : z1.2 = s := by
        simp only [byteKeyImpl, StateT.run_lift, support_bind, support_pure, Set.mem_iUnion,
          Set.mem_singleton_iff, exists_prop] at hz1
        obtain ⟨_, _, rfl⟩ := hz1
        rfl
      have hcount : ¬ WorldCounted (hs := HashSpec) (C := C) (KeyedCellInput (C := C) cell)
          (.inl m) := id
      refine (ih z1.1 n (hk z1.1) ?_ z1.2 k (hs1 ▸ hs) z hz)
      simpa [hcount] using hn.2 z1.1
    · simp only [byteKeyImpl, keyHashStep, StateT.run_mk, support_map, Set.mem_image] at hz1
      obtain ⟨r, hr, rfl⟩ := hz1
      obtain ⟨S, hS, hcache⟩ := hs
      by_cases hx : KeyedCellInput (C := C) cell x
      · obtain ⟨k0, o0, rfl⟩ := hx
        have hcount : WorldCounted (hs := HashSpec) (C := C) (KeyedCellInput (C := C) cell)
            (.inr (.inl (cellOf (C := C) cell k0 o0))) := ⟨k0, o0, rfl⟩
        have hn1 : 0 < n := hn.1.resolve_left (not_not.2 hcount)
        have h1 : KeyedCellsBound (C := C) cell r.2 (k + 1) := by
          refine ⟨Insert.insert k0 S, (Finset.card_insert_le k0 S).trans (by omega),
            fun key o h => ?_⟩
          rcases randomOracle_run_new _ _ r hr _ h with e | e
          · exact (hc.cellOf_inj e).1 ▸ Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hcache key o e)
        have h2 := ih r.1 (n - 1) (hk r.1) (by simpa [hcount] using hn.2 r.1) _ (k + 1) h1 z hz
        exact h2.mono (by omega)
      · have hcount : ¬ WorldCounted (hs := HashSpec) (C := C) (KeyedCellInput (C := C) cell)
            (.inr (.inl x)) := hx
        have h1 : KeyedCellsBound (C := C) cell r.2 k := by
          refine ⟨S, hS, fun key o h => ?_⟩
          rcases randomOracle_run_new _ _ r hr _ h with e | e
          · exact absurd ⟨key, o, e.symm⟩ hx
          · exact hcache key o e
        exact ih r.1 n (hk r.1) (by simpa [hcount] using hn.2 r.1) _ k h1 z hz
    · exact ht.elim

/-- The base table answers no PRF, mask or stream cell. -/
private theorem keyedCellsBound_baseCache (Th : HashInput → HashOutput) :
    KeyedCellsBound (C := C) (keyCell (C := C)) (baseCache Th) 0 := by
  refine ⟨∅, le_rfl, fun key o h => absurd ?_ h⟩
  rcases o with _ | x | ⟨x, message, J⟩
  · exact baseCache_streamKeyInput Th key
  · exact baseCache_prfInput Th key x
  · exact baseCache_maskInput Th key x message J

/-- A setup input is no keyed cell. -/
theorem setupBytes_not_keyedCell (q : SetupQuery C) (hq : ∀ k, q ≠ .streamKey k) :
    ¬ KeyedCellInput (C := C) (keyCell (C := C)) (setupBytes q) := by
  rintro ⟨k, o, e⟩
  rcases o with _ | x | ⟨x, message, J⟩
  · exact setupBytes_ne_streamCell q hq k e
  · obtain ⟨rest, hr⟩ := setupBytes_tag q
    change setupBytes q = Tsig.tag "thlxmss-prf" ++ k.bytes.toList ++ x.encode.bytes.toList at e
    rw [hr, List.append_assoc] at e
    cases q
    all_goals simp only [setupTagName] at e
    all_goals first
      | exact absurd rfl (hq _)
      | exact tag_append_ne (by decide) (by decide) (k := 8) (by decide) (by decide +kernel) _ _ e
  · obtain ⟨rest, hr⟩ := setupBytes_tag q
    change setupBytes q = Tsig.tag "thlxmss-mask" ++ k.bytes.toList ++ x.encode.bytes.toList ++
      message.bytes.toList ++ Tsig.quorumBytes J at e
    rw [hr] at e
    simp only [List.append_assoc] at e
    cases q
    all_goals simp only [setupTagName] at e
    all_goals first
      | exact absurd rfl (hq _)
      | exact tag_append_ne (by decide) (by decide) (k := 8) (by decide) (by decide +kernel) _ _ e

/-- The setup avoids the keyed cells. -/
private theorem setupFree_keyedCell : SetupFree (C := C) (KeyedCellInput (C := C) (keyCell (C := C))) where
  commit phase i j reveal := setupBytes_not_keyedCell (.commit phase i j reveal) (fun _ h => by cases h)
  derive phase kind parts := setupBytes_not_keyedCell (.derive phase kind parts) (fun _ h => by cases h)
  sharedKeys phase keys := setupBytes_not_keyedCell (.sharedKeys phase keys) (fun _ h => by cases h)
  voteSeed publicParam := setupBytes_not_keyedCell (.voteSeed publicParam) (fun _ h => by cases h)

/-- Only adversary calls can fill keyed cells during seed generation. Count its start, each
setup round and the vote. -/
theorem seedPhase_keyedCellsBound (hn : C.n ≤ 32) (D : Coalition C) (net : NetAdversary HashSpec C E)
    (start step : ℕ) (hstart : IsQueryBoundP net.start (IsNetHash HashSpec) start)
    (hstep : ∀ state sent, IsQueryBoundP (net.round state sent) (IsNetHash HashSpec) step)
    (Th : HashInput → HashOutput) :
    ∀ z ∈ support ((simulateQ (byteKeyImpl aes)
        (seedPhase (E := E) (hiddenHash (romHash C aes) D) D (liftNet net))).run
        (KeyState.init (baseCache Th))),
      KeyedCellsBound (C := C) (keyCell (C := C)) z.2.hash
        (start + (setupRounds + 1) * step) := fun z hz => by
  have h := keyedCellsBound_run aes (cellTags_keyCell hn) _ _ (seedPhase_noStream aes D _
    (reach_liftStreams_of (fun _ => trivial) (fun _ => trivial) _)
    fun _ _ => reach_liftStreams_of (fun _ => trivial) (fun _ => trivial) _)
    (seedPhase_bound_of_free setupFree_keyedCell aes D net start step hstart hstep) _ 0
    (keyedCellsBound_baseCache Th) z hz
  rwa [Nat.zero_add] at h

/-- A computation whose calls have `Pq` makes no call of `Pc`, when no call of `Pq` is in `Pc`. -/
theorem isQueryBoundP_zero_of_reach {κ : Type} {spec : OracleSpec κ} {Pq Pc : κ → Prop} {α : Type}
    {Q : α → Prop} (hP : ∀ t, Pq t → ¬ Pc t) :
    ∀ oa : OracleComp spec α, Reach Pq Q oa → IsQueryBoundP oa Pc 0
  | .pure _, _ => isQueryBoundP_pure _ _ _
  | .liftBind t k, h => by
    change IsQueryBoundP (liftM (OracleSpec.query t) >>= k) Pc 0
    rw [isQueryBoundP_query_bind_iff]
    refine ⟨Or.inl (hP t h.1), fun u => ?_⟩
    simpa [hP t h.1] using isQueryBoundP_zero_of_reach hP (k u) (h.2 u)

/-- A call to the byte oracle off the keyed cells. -/
def OffKeyedCells : (unifSpec + HashSpec).Domain → Prop
  | .inl _ => True
  | .inr x => ¬ KeyedCellInput (C := C) (keyCell (C := C)) x

/-- **The family calls no keyed cell in the clear.** Its vote on the byte oracle and the public
steps of its programs call no stream cell, no PRF cell and no mask cell. A vote or a public step
that calls a keyed cell under a hidden key reads a value of that key from the byte oracle, so the
count of the byte calls at the hidden keys has no bound for it. -/
structure MpcFamily.KeyedCellsFree (F : MpcFamily C) : Prop where
  vote_unkeyed : ∀ (aes : Aes) (publicParam : PublicParam) (request : F.Request) (out : F.Out),
    AllQueriesSatisfy (F.runVote (romHash C aes) publicParam request out) (OffKeyedCells (C := C))
  program_unkeyed : ∀ (publicParam : PublicParam) (request : F.Request),
    ∀ i ∈ F.program publicParam request,
      i.Admissible fun input => ¬ KeyedCellInput (C := C) (keyCell (C := C)) (lanesBytes input)

/-- A family that calls no keyed cell calls no stream cell. -/
theorem MpcFamily.KeyedCellsFree.keyCellsFree {F : MpcFamily C} (unkeyed : F.KeyedCellsFree) :
    F.KeyCellsFree where
  vote_offCells aes publicParam request out :=
    (unkeyed.vote_unkeyed aes publicParam request out).mono fun t ht => by
      rcases t with _ | x
      · trivial
      · exact fun k e => ht ⟨k, none, e⟩
  program_lanesOff publicParam request i hi :=
    (unkeyed.program_unkeyed publicParam request i hi).mono fun _ hin k e => hin ⟨k, none, e⟩

/-- The vote on the hidden hash of a family that calls no keyed cell calls no keyed cell. -/
theorem MpcFamily.KeyedCellsFree.runVote_keyedFree {F : MpcFamily C} (unkeyed : F.KeyedCellsFree)
    (D : Coalition C) (publicParam : PublicParam) (request : F.Request) (out : F.Out) :
    IsQueryBoundP (F.runVote (hiddenHash (romHash C aes) D) publicParam request out)
      (WorldCounted (hs := HashSpec) (C := C) (KeyedCellInput (C := C) (keyCell (C := C)))) 0 := by
  rw [F.runVote_hiddenHash]
  refine liftStreams_bound (isQueryBoundP_zero_of_reach (Pq := OffKeyedCells (C := C)) ?_ _
    (reach_of_allQueries _ (unkeyed.vote_unkeyed aes publicParam request out)))
  intro t ht hc
  rcases t with _ | x
  · exact hc
  · exact ht hc

end ThresholdLeanXmss.Mpc
