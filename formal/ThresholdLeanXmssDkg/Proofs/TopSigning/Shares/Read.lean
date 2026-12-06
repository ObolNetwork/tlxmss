module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Shares.Lazy

/-!
# The lazy pads from states that hold the pads

`TopParts.PadsHeld pads s` says that from each extension of `s`, each pad cell of `lazyPart` is a
read of its pad with no change of the state.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration.TopParts

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

section World

variable {X : Type} [DecidableEq X] {Dset : Set HashInput} {enc : X → HashInput} {p : X → Prop}

/-- The ideal world passes the first computation's output and final state to its continuation.
-/
theorem world_run_bind {α β : Type} (oa : OracleComp (DeriveOverSpec X) α)
    (k : α → OracleComp (DeriveOverSpec X) β) (s : DeriveState {x // p x}) :
    (world Dset enc p (oa >>= k)).run s =
      (world Dset enc p oa).run s >>= fun z => (world Dset enc p (k z.1)).run z.2 := by
  simp only [world, simulateQ_bind, StateT.run_bind]

/-- A computation that is a read with no change of the state on the states `G` is its value. -/
private theorem lawEqOn_pure_of_run {G : DeriveState {x // p x} → Prop} {α : Type}
    (oa : OracleComp (DeriveOverSpec X) α) (a : α) (h : ∀ s, G s → (world Dset enc p oa).run s = pure (a, s)) :
    LawEqOn Dset enc p G oa (pure a) := by
  intro β k s hs
  rw [world_run_bind, h s hs, pure_bind, pure_bind]

/-- A list of reads with no change of the state is the list of their values. -/
private theorem world_run_mapM_pure {α β : Type} (f : α → OracleComp (DeriveOverSpec X) β) (g : α → β)
    (s : DeriveState {x // p x}) :
    ∀ (l : List α), (∀ j ∈ l, (world Dset enc p (f j)).run s = pure (g j, s)) →
      (world Dset enc p (l.mapM f)).run s = pure (l.map g, s)
  | [], _ => by simp [world]
  | j :: l, h => by
    rw [List.mapM_cons, world_run_bind, h j List.mem_cons_self, pure_bind, world_run_bind,
      world_run_mapM_pure f g s l fun j hj => h j (List.mem_cons_of_mem _ hj), pure_bind]
    simp [world]

/-- Each run extends its start state. -/
theorem world_run_extends {α : Type} (oa : OracleComp (DeriveOverSpec X) α) (s : DeriveState {x // p x}) :
    ∀ z ∈ support ((world Dset enc p oa).run s), DeriveExtends s z.2 :=
  fun _ hz => deriveIdeal_run_extends _ s hz

end World

variable {C : Committee} (D : Coalition C) (u : {n : KeyName C // Hidden D n} → Seed) (w : SeedPriv C)
  (enc : TopX C D → HashInput)

/-- **A state that holds the pads** supplies each pad from the mask cell shared with the last
honest quorum operator. Every extension of the state can read these cells without a cache
update. -/
def PadsHeld (pads : CellPadIndex C → Digest) (s : DeriveState {x // TopMatched D x}) : Prop :=
  ∀ s', DeriveExtends s s' → ∀ (dealer : Tsig.Dealer C), dealer.pairKeys = (mergePriv D w (placePriv D u)).pair →
    ∀ (J : C.Quorum) (last : C.Party), (honestSigners D J).getLast? = some last →
    ∀ i ∈ (honestSigners D J).dropLast, ∀ b c,
      (world (topDset D w) enc (TopMatched D)
        ((namedOver D u).mask ((dealer.keys i).pairKey last) (padPoint b c) ⟨0, 0, 1, 0⟩ J)).run s' =
        pure (pads (b, J, c, i), s')

variable {D u w enc}

/-- Every ideal run preserves the pad values held in its initial cache. -/
theorem runClosed_padsHeld (pads : CellPadIndex C → Digest) :
    RunConsistent (topDset D w) enc (TopMatched D) (PadsHeld D u w enc pads) :=
  fun oa s hs z hz s' hs' => hs s' (deriveExtends_trans (world_run_extends oa s z hz) hs')

/-- Every list member that differs from the last remains when the last element is removed. -/
theorem mem_dropLast_of_ne {l : List C.Party} {last i : C.Party} (hlast : l.getLast? = some last)
    (hi : i ∈ l) (hne : i ≠ last) : i ∈ l.dropLast := by
  have hl : l ≠ [] := by rintro rfl; simp at hlast
  have e : l.getLast hl = last := by rw [List.getLast?_eq_some_getLast hl] at hlast; exact Option.some.inj hlast
  rw [← List.dropLast_concat_getLast hl, e, List.mem_append, List.mem_singleton] at hi
  exact hi.resolve_right hne

/-- **`lazyPart` is `simPart` from the states that hold the pads**, for an honest operator of the
quorum at a top point of its top key. -/
private theorem lazyPart_lawEq_simPart (pads : CellPadIndex C → Digest) (st : Tsig.SignerState C)
    (hst : KeysPlaced D u w st) (i : C.Party) (J : C.Quorum) (hi : i ∉ D.1) (hiJ : i ∈ J.1)
    (b : Fin (2 ^ LAYER_HEIGHT)) (tree : Tsig.BottomTree) (c : Option (Fin V × Fin CHAIN_LENGTH)) :
    LawEqOn (topDset D w) enc (TopMatched D) (PadsHeld D u w enc pads)
      (lazyPart (namedOver D u) D st i J b tree (padPoint b c))
      (simPart (namedOver D u) D pads st i J b tree (padPoint b c)) := by
  have hmem : i ∈ honestSigners D J := by
    simp only [honestSigners, List.mem_filter, decide_eq_true_eq]
    exact ⟨List.mem_finRange i, hiJ, hi⟩
  unfold lazyPart simPart
  split
  · next last hlast =>
    split_ifs with hil
    · simp only [idealTopPart, topSimulatedPart, hlast, hil, ite_true, pointCell_padPoint]
      refine LawEqOn.bind_right (runClosed_padsHeld pads) _ fun value _ => ?_
      refine LawEqOn.bind_right (runClosed_padsHeld pads) _ fun known _ => ?_
      refine ((lawEqOn_pure_of_run _ ((honestSigners D J).dropLast.map fun j => pads (b, J, c, j))
        fun s hs => ?_).bind_left _).trans (LawEqOn.of_eq (pure_bind _ _))
      exact world_run_mapM_pure _ (fun j => pads (b, J, c, j)) s _ fun j hj =>
        hs s (deriveExtends_refl s) st.dealer hst.2 J last hlast j hj b c
    · rw [pointCell_padPoint, hlast]
      simp only [hil, ite_false]
      have hdrop := mem_dropLast_of_ne hlast hmem hil
      refine lawEqOn_pure_of_run (Dset := topDset D w) (enc := enc) (p := TopMatched D)
        ((namedOver D u).mask ((st.dealer.keys i).pairKey last) (padPoint b c) ⟨0, 0, 1, 0⟩ J)
        (pads (b, J, c, i)) fun s hs => ?_
      have h := hs s (deriveExtends_refl s) st.dealer hst.2 J last hlast i hdrop b c
      exact h
  · next hnone =>
    rw [List.getLast?_eq_none_iff] at hnone
    rw [hnone] at hmem
    exact absurd hmem List.not_mem_nil

/-- One step of the forger with `lazyPart` and with `simPart pads`, from the states that hold the
pads. -/
private theorem callImplOver_lawEq_lazy (top : GenTree) (pads : CellPadIndex C → Digest)
    (t : ((unifSpec + HashSpec) + (Tsig.OperatorSpec C + TopSessionSpec C)).Domain)
    (f : List (unifSpec + HashSpec).Domain × Bool) (s : Tsig.SignerState C) (hs : KeysPlaced D u w s) :
    LawEqOn (topDset D w) enc (TopMatched D) (PadsHeld D u w enc pads)
      (((callImplOver (namedOver D u) forgerOver
        (topFlagAnswerOver (namedOver D u) D (lazyPart (namedOver D u) D)
          (realTopSearch (namedOver D u)) top) t).run f).run s).run
      (((callImplOver (namedOver D u) forgerOver
        (topFlagAnswerOver (namedOver D u) D (simPart (namedOver D u) D pads)
          (realTopSearch (namedOver D u)) top) t).run f).run s).run := by
  rcases t with t | request | request
  · exact LawEqOn.refl _
  · exact LawEqOn.refl _
  · simp only [callImplOver, QueryImpl.add_apply_inr, StateT.run_mk]
    refine LawEqOn.bind_left ?_ _
    exact (topFlagAnswerOver_lawEq (u := u) (enc := enc) (runClosed_padsHeld pads) _ _
      (fun st hst i J hi hiJ b tree c => lazyPart_lawEq_simPart pads st hst i J hi hiJ b tree c) _ top s hs
        request).map (·, ∅)

/-- **The forger run with `lazyPart` is the forger run with `simPart pads`** from the states that
hold the pads, for each inner state with the keys of the dealer. -/
theorem lazyRun_lawEq_simRun (hn : C.n ≤ 32) (top : GenTree) (pads : CellPadIndex C → Digest) {α : Type}
    (oa : OracleComp ((unifSpec + HashSpec) + (Tsig.OperatorSpec C + TopSessionSpec C)) α)
    (f : List (unifSpec + HashSpec).Domain × Bool) (s : Tsig.SignerState C) (hs : KeysPlaced D u w s) :
    LawEqOn (topDset D w) enc (TopMatched D) (PadsHeld D u w enc pads)
      (((simulateQ (callImplOver (namedOver D u) forgerOver
        (topFlagAnswerOver (namedOver D u) D (lazyPart (namedOver D u) D)
          (realTopSearch (namedOver D u)) top)) oa).run f).run s).run
      (((simulateQ (callImplOver (namedOver D u) forgerOver
        (topFlagAnswerOver (namedOver D u) D (simPart (namedOver D u) D pads)
          (realTopSearch (namedOver D u)) top)) oa).run f).run s).run :=
  lawEq_simulateQ_same _ _ (runClosed_padsHeld pads) (KeysPlaced D u w)
    (fun t' f s hs => callImplOver_lawEq_lazy top pads t' f s hs)
    (fun t' f s hs => callImplOver_keysPlaced hn top _ _ t' f s hs) oa f s hs

end ThresholdLeanXmss.Dkg.TreeGeneration.TopParts
