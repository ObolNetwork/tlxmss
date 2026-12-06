module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.Real

/-!
# Writes of uniform values into empty cells

A write of a fresh uniform answer into an empty cell of the byte oracle is a lazy draw
(`coupleProgrammedWrite_presample`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {C : Committee}

/-- The answer `v` at the cell `x` of `s` if the cell is empty. -/
def coupleProgrammedWrite (x : HashInput) (v : HashOutput) (s : HashSpec.QueryCache) :
    HashSpec.QueryCache :=
  if s x = none then s.cacheQuery x v else s

/-- **A write of a fresh uniform answer is a lazy draw.** -/
theorem coupleProgrammedWrite_presample {α : Type}
    (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α) (x : HashInput)
    (s : HashSpec.QueryCache) (c : (StreamInput C →ₒ Bit).QueryCache) :
    (fun r => (r.1, r.2.2)) <$> (simulateQ worldImpl oa).run (s, c) =ᵈ
      (($ᵗ HashOutput) >>= fun v => (fun r => (r.1, r.2.2)) <$>
        (simulateQ worldImpl oa).run (coupleProgrammedWrite x v s, c)) := by
  by_cases hx : s x = none
  · simp only [coupleProgrammedWrite, hx, ↓reduceIte]
    exact worldImpl_presample_cell oa x s c hx
  · simp only [coupleProgrammedWrite, hx, ↓reduceIte]
    exact (OracleComp.EvalDistEq.bind_const _ _).symm

/-- The writes of `g k` at the cell `x` for each entry `(x, k)` of `L`, in order. -/
def coupleProgrammedWrites {K : Type} (L : List (HashInput × K)) (g : K → HashOutput)
    (s : HashSpec.QueryCache) : HashSpec.QueryCache :=
  L.foldl (fun s p => coupleProgrammedWrite p.1 (g p.2) s) s

private theorem coupleProgrammedWrites_congr {K : Type} (L : List (HashInput × K)) (g g' : K → HashOutput)
    (h : ∀ p ∈ L, g p.2 = g' p.2) (s : HashSpec.QueryCache) :
    coupleProgrammedWrites L g s = coupleProgrammedWrites L g' s := by
  induction L generalizing s with
  | nil => rfl
  | cons p L ih =>
    simp only [coupleProgrammedWrites, List.foldl_cons]
    rw [h p List.mem_cons_self]
    exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) _

/-- For an encoding of the values with the uniform law, the writes of the values of a uniform
table at the cells of `L`, with distinct keys, leave the law of the result and of the
streams of each computation. -/
theorem coupleProgrammedWrites_uniform {K R : Type} [Finite K] [DecidableEq K] [Finite R] [Nonempty R]
    [SampleableType R] [SampleableType (K → R)] (enc : R → HashOutput)
    (henc : (enc <$> ($ᵗ R : ProbComp R)) =ᵈ ($ᵗ HashOutput : ProbComp HashOutput)) {α : Type}
    (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α) :
    ∀ (L : List (HashInput × K)), (L.map Prod.snd).Nodup →
      ∀ (s : HashSpec.QueryCache) (c : (StreamInput C →ₒ Bit).QueryCache),
      (fun r => (r.1, r.2.2)) <$> (simulateQ worldImpl oa).run (s, c) =ᵈ
        (($ᵗ (K → R)) >>= fun f => (fun r => (r.1, r.2.2)) <$>
          (simulateQ worldImpl oa).run (coupleProgrammedWrites L (fun k => enc (f k)) s, c))
  | [], _, s, c => by
    simp only [coupleProgrammedWrites, List.foldl_nil]
    exact (OracleComp.EvalDistEq.bind_const _ _).symm
  | (x, k) :: L, hnd, s, c => by
    have hk : k ∉ L.map Prod.snd := (List.nodup_cons.1 hnd).1
    have hL : (L.map Prod.snd).Nodup := (List.nodup_cons.1 hnd).2
    have hrest : ∀ (u : K → R) (v : R) (s' : HashSpec.QueryCache),
        coupleProgrammedWrites L (fun k' => enc (Function.update u k v k')) s' =
          coupleProgrammedWrites L (fun k' => enc (u k')) s' := by
      intro u v s'
      refine coupleProgrammedWrites_congr L _ _ (fun p hp => ?_) s'
      have hne : p.2 ≠ k := fun e => hk (e ▸ List.mem_map_of_mem hp)
      simp only [Function.update_of_ne hne]
    let run := fun s' : HashSpec.QueryCache =>
      (fun r => (r.1, r.2.2)) <$> (simulateQ worldImpl oa).run (s', c)
    calc run s
        =ᵈ (($ᵗ HashOutput) >>= fun y => run (coupleProgrammedWrite x y s)) :=
          coupleProgrammedWrite_presample oa x s c
      _ =ᵈ ((enc <$> ($ᵗ R)) >>= fun y => run (coupleProgrammedWrite x y s)) :=
          (EvalDistEq.bind_left henc _).symm
      _ =ᵈ (($ᵗ R) >>= fun v => ($ᵗ (K → R)) >>= fun u =>
            run (coupleProgrammedWrites L (fun k' => enc (u k')) (coupleProgrammedWrite x (enc v) s))) := by
          rw [bind_map_left]
          exact EvalDistEq.bind_right _ fun v =>
            coupleProgrammedWrites_uniform enc henc oa L hL (coupleProgrammedWrite x (enc v) s) c
      _ = (($ᵗ R) >>= fun v => ($ᵗ (K → R)) >>= fun u =>
            (pure (Function.update u k v) : ProbComp (K → R))) >>= fun f =>
            run (coupleProgrammedWrites ((x, k) :: L) (fun k' => enc (f k')) s) := by
          simp only [bind_assoc, pure_bind, coupleProgrammedWrites, List.foldl_cons,
            Function.update_self]
          refine bind_congr fun v => bind_congr fun u => ?_
          have := hrest u v (coupleProgrammedWrite x (enc v) s)
          simp only [coupleProgrammedWrites] at this
          rw [this]
      _ =ᵈ (($ᵗ (K → R)) >>= fun f =>
            run (coupleProgrammedWrites ((x, k) :: L) (fun k' => enc (f k')) s)) :=
          EvalDistEq.bind_left (uniform_update_evalDistEq k) _

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing
