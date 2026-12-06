module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Matching.MatchedPartsRows
public import ThresholdLeanXmssDkg.Proofs.TopSigning.Matching.Frame

/-!
# Replay and exchange of the top rows

Replay identifies the target at each opened position. Exchanging the masked rows then gives the
ideal row law.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec
open ThresholdLeanXmss.Reduction.MapMonad

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee}

private theorem xor_xor_self_left (a b : Digest) : Tsig.xor (Tsig.xor a b) a = b := by
  simp [Tsig.xor]

/-- With a fixed hash, the row of chain `l` of key `e` unmasks the chain value at an opened
position `mu` to `F(x_{l, mu})`. -/
private theorem unmask_chainRowAt_chain (hash : Tsig.Hash C Id) (seeds : C.Term → Seed)
    (publicParam : PublicParam) (layer : Layer) (e : UInt32) (l : Fin V) (mu : Fin CHAIN_LENGTH)
    (hmu : mu.val < CHAIN_LENGTH - 1) :
    Tsig.unmask (chainRowAt hash publicParam seeds layer e l).run mu
        (chain hash.lanes publicParam layer e l 0 mu
          (by have := mu.isLt; simp only [CHAIN_LENGTH] at *; omega)
          (Tsig.F hash seeds (.chain layer e l ⟨0, by decide⟩)).run).run =
      (Tsig.F hash seeds (.chain layer e l mu)).run := by
  match mu with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ =>
    show Tsig.xor (Tsig.xor _ _) _ = _
    exact xor_xor_self_left _ _
  | ⟨2, _⟩ =>
    show Tsig.xor (Tsig.xor _ _) _ = _
    exact xor_xor_self_left _ _
  | ⟨n + 3, h⟩ => exact absurd hmu (by simp only [CHAIN_LENGTH]; omega)

/-- With a fixed hash, the chain value `l` of the top signature of a built bottom tree `b` with
the codeword `x` is the walk of chain `l` from `F(x_{l, 0})` to position `x_l`. -/
private theorem chainValues_of_bottomTree (hash : Tsig.Hash C Id) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (top : Tsig.TopTree) (b : Fin (2 ^ LAYER_HEIGHT)) {tree : Tsig.BottomTree}
    (htree : (Tsig.bottomTree hash publicParam seeds top b).run = some tree)
    {x : Vector (Fin CHAIN_LENGTH) V}
    (hx : codeword? (messageDigest hash.lanes publicParam .top (topKey b) tree.root.toArray
      tree.topSignature.randomizer).run = some x) (l : Fin V) :
    tree.topSignature.chainValues[l] = (chain hash.lanes publicParam .top (topKey b) l 0 x[l]
      (by have := x[l].isLt; omega) (Tsig.F hash seeds (.chain .top (topKey b) l ⟨0, by decide⟩)).run).run := by
  have hots : (otsSign hash.lanes publicParam (Tsig.thresholdPrf hash seeds) .top (topKey b)
      tree.root.toArray).run = some (tree.topSignature.randomizer, tree.topSignature.chainValues) := by
    unfold Tsig.bottomTree at htree
    rw [Id.run_bind, HashSig.ofFnInOrder_run, Id.run_bind, HashSig.ofFnInOrder_run, Id.run_bind,
      Id.run_bind] at htree
    split at htree
    · rename_i found hfound
      rw [Id.run_bind, Id.run_bind] at htree
      split at htree
      · exact absurd htree (by simp)
      · rw [Id.run_pure, Option.some.injEq] at htree
        subst htree
        exact hfound
    · exact absurd htree (by simp)
  change (otsSign (HashSig.pureHash fun a => (hash.lanes a).run) publicParam (Tsig.thresholdPrf hash seeds) .top
    (topKey b) tree.root.toArray).run = some _ at hots
  rw [otsSign_run, Option.map_eq_some_iff] at hots
  obtain ⟨⟨rho, x'⟩, hfind, hxy⟩ := hots
  obtain ⟨hrho, hy⟩ := Prod.mk.inj hxy
  rw [Internal.findCodeword_eq] at hfind
  obtain ⟨-, -, -, -, hcw, -⟩ := Wots.findFirst_spec hfind
  rw [show rho = tree.topSignature.randomizer from hrho] at hcw
  have hxx : x' = x := Option.some.inj (hcw.symm.trans hx)
  subst hxx
  have hs := Tsig.chainStarts_thresholdPrf hash seeds publicParam .top (topKey b) l
  simp only [Fin.getElem_fin] at hs
  rw [← hy]
  simp only [Fin.getElem_fin, Vector.getElem_ofFn, hs]
  rfl

/-- With a fixed hash, the chain value `l` of the top signature of a built bottom tree `b` with the
codeword `x` unmasks under the row of the top tree of the dealer at an opened position to
`F(x_{l, x_l})`. This is the identity of `signatureTarget` and `dealerTarget` at one opened
point. -/
private theorem unmask_dealerTree_topSignature (hash : Tsig.Hash C Id) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (top : Tsig.TopTree) (b : Fin (2 ^ LAYER_HEIGHT)) {tree : Tsig.BottomTree}
    (htree : (Tsig.bottomTree hash publicParam seeds top b).run = some tree)
    {x : Vector (Fin CHAIN_LENGTH) V}
    (hx : codeword? (messageDigest hash.lanes publicParam .top (topKey b) tree.root.toArray
      tree.topSignature.randomizer).run = some x) (l : Fin V) (hl : x[l].val < CHAIN_LENGTH - 1) :
    Tsig.unmask (dealerTree hash publicParam seeds .top).run.cpk[b][l] x[l]
        tree.topSignature.chainValues[l] =
      (Tsig.F hash seeds (.chain .top (topKey b) l x[l])).run := by
  rw [dealerTree_top_cpk, chainValues_of_bottomTree hash publicParam seeds top b htree hx l]
  exact unmask_chainRowAt_chain hash seeds publicParam .top (topKey b) l x[l] hl

/-- `unmask_dealerTree_topSignature` over the image of a hash under a map of monads into `Id`, such
as the run on a fixed byte hash and a fixed table (`deriveReadImpl`). -/
private theorem unmask_dealerTree_topSignature_map {m : Type → Type} [Monad m] [LawfulMonad m]
    (φ : ∀ {β : Type}, m β → Id β) (map_pure : ∀ {β : Type} (b : β), φ (pure b) = pure b)
    (map_bind : ∀ {β γ : Type} (x : m β) (f : β → m γ), φ (x >>= f) = φ x >>= fun b => φ (f b))
    (hash : Tsig.Hash C m) (publicParam : PublicParam) (seeds : C.Term → Seed) (top : Tsig.TopTree)
    (b : Fin (2 ^ LAYER_HEIGHT)) {tree : Tsig.BottomTree}
    (htree : (φ (Tsig.bottomTree hash publicParam seeds top b)).run = some tree)
    {x : Vector (Fin CHAIN_LENGTH) V}
    (hx : codeword? (φ (messageDigest hash.lanes publicParam .top (topKey b) tree.root.toArray
      tree.topSignature.randomizer)).run = some x) (l : Fin V) (hl : x[l].val < CHAIN_LENGTH - 1) :
    Tsig.unmask (φ (dealerTree hash publicParam seeds .top)).run.cpk[b][l] x[l]
        tree.topSignature.chainValues[l] =
      (φ (Tsig.F hash seeds (.chain .top (topKey b) l x[l]))).run := by
  rw [bottomTree_map_monad φ map_pure map_bind] at htree
  rw [messageDigest, th_map_monad φ map_pure map_bind] at hx
  rw [dealerTree_map φ map_pure map_bind, F_map_monad φ map_pure map_bind]
  exact unmask_dealerTree_topSignature (Mpc.mapHash φ hash) publicParam seeds top b htree hx l hl

section Ideal

variable {X : Type} [DecidableEq X] (enc : X → HashInput) (p : X → Prop) (Dset : Set HashInput)

/-- **A read-only value** is a possible output of a run that uses no coins, adds no cache
entries and logs only inputs already in the log. -/
def ReadOnlyAt {α : Type} (s : DeriveState {x // p x}) (oa : OracleComp (DeriveOverSpec X) α)
    (a : α) : Prop :=
  IsQueryBoundP (simulateQ (deriveRestrictImpl enc p) (simulateQ deriveOverImpl oa)) IsDeriveCoin 0 ∧
    ∃ z ∈ support ((simulateQ (deriveIdealImpl Dset) (simulateQ (deriveRestrictImpl enc p)
      (simulateQ deriveOverImpl oa))).run s), z.1 = a ∧ z.2.cache = s.cache ∧ z.2.table = s.table ∧
        ∀ e ∈ z.2.log, e ∈ s.log

/-- The run on the fixed byte hash and the fixed table that extend the state `s`. -/
private def readAt {β : Type} (s : DeriveState {x // p x}) (oa : OracleComp (DeriveOverSpec X) β) : Id β :=
  simulateQ (deriveReadImpl (fun t => (s.cache t).getD default) (fun x => (s.table x).getD default))
    (simulateQ (deriveRestrictImpl enc p) (simulateQ deriveOverImpl oa))

variable {enc p Dset}

private theorem readAt_of_readOnlyAt {α : Type} {s : DeriveState {x // p x}}
    {oa : OracleComp (DeriveOverSpec X) α} {a : α} (h : ReadOnlyAt enc p Dset s oa a) :
    (readAt enc p s oa).run = a := by
  obtain ⟨hcoin, z, hz, rfl, hc, ht, -⟩ := h
  refine (deriveIdeal_run_read _ hcoin s hz ⟨hc, ht⟩ _ _ (fun t v hv => ?_) (fun x v hv => ?_)).symm
  · simp [hv]
  · simp [hv]

/-- Each run of a read-only value from its state gives the value, adds no answer and logs only
logged inputs. -/
theorem ReadOnlyAt.mem_support {α : Type} {s : DeriveState {x // p x}}
    {oa : OracleComp (DeriveOverSpec X) α} {a : α} (h : ReadOnlyAt enc p Dset s oa a)
    {z' : α × DeriveState {x // p x}}
    (hz' : z' ∈ support ((simulateQ (deriveIdealImpl Dset) (simulateQ (deriveRestrictImpl enc p)
      (simulateQ deriveOverImpl oa))).run s)) : z'.1 = a ∧ LogEquiv s z'.2 := by
  obtain ⟨hcoin, z, hz, rfl, hc, ht, hlog⟩ := h
  obtain ⟨e1, e2, e3, l, hl, hl'⟩ :=
    deriveIdeal_run_replay _ hcoin s hz ⟨hc, ht⟩ s (deriveExtends_refl s) hz'
  refine ⟨e1, e2.symm, e3.symm, fun e => ⟨fun he => ?_, fun he => ?_⟩⟩
  · rw [hl']
    exact List.mem_append_left _ he
  · rw [hl', List.mem_append] at he
    rcases he with he | he
    · exact he
    · exact hlog e (by rw [hl]; exact List.mem_append_right _ he)

/-- A read-only value stays read-only in each state with more answers and more logged inputs. -/
theorem ReadOnlyAt.mono {α : Type} {s s' : DeriveState {x // p x}}
    {oa : OracleComp (DeriveOverSpec X) α} {a : α} (h : ReadOnlyAt enc p Dset s oa a)
    (hs : DeriveExtends s s') (hlog : ∀ e ∈ s.log, e ∈ s'.log) : ReadOnlyAt enc p Dset s' oa a := by
  obtain ⟨hcoin, z, hz, rfl, hc, ht, hzlog⟩ := h
  obtain ⟨z', hz'⟩ := support_nonempty ((simulateQ (deriveIdealImpl Dset)
    (simulateQ (deriveRestrictImpl enc p) (simulateQ deriveOverImpl oa))).run s')
  obtain ⟨e1, e2, e3, l, hl, hl'⟩ := deriveIdeal_run_replay _ hcoin s hz ⟨hc, ht⟩ s' hs hz'
  refine ⟨hcoin, z', hz', e1, e2, e3, fun e he => ?_⟩
  rw [hl', List.mem_append] at he
  rcases he with he | he
  · exact he
  · exact hlog e (hzlog e (by rw [hl]; exact List.mem_append_right _ he))

/-- The first part of a read-only bind is read-only, and so is its continuation at the value of
the first part. -/
theorem ReadOnlyAt.of_bind {α β : Type} {s : DeriveState {x // p x}}
    {oa : OracleComp (DeriveOverSpec X) α} {k : α → OracleComp (DeriveOverSpec X) β} {c : β}
    (h : ReadOnlyAt enc p Dset s (oa >>= k) c) :
    ∃ a, ReadOnlyAt enc p Dset s oa a ∧ ReadOnlyAt enc p Dset s (k a) c := by
  obtain ⟨hcoin, z, hz, rfl, hc, ht, hlog⟩ := h
  simp only [simulateQ_bind] at hcoin hz
  obtain ⟨hcoin₁, hcoin₂⟩ := isQueryBoundP_zero_of_bind _ _ hcoin
  rw [StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  have hsy := deriveIdeal_run_extends (Dset := Dset) _ s hy
  have hyz := deriveIdeal_run_extends (Dset := Dset) _ y.2 hz
  have hyc : y.2.cache = s.cache := queryCache_eq_of_extends
    (fun t v h => by rw [← hc]; exact hyz.1 t v h) hsy.1
  have hyt : y.2.table = s.table := queryCache_eq_of_extends
    (fun x v h => by rw [← ht]; exact hyz.2 x v h) hsy.2
  obtain ⟨l, hl⟩ := deriveIdeal_run_log (Dset := Dset) _ y.2 hz
  have hylog : ∀ e ∈ y.2.log, e ∈ s.log := fun e he =>
    hlog e (by rw [hl]; exact List.mem_append_left _ he)
  have hcoin₂' := hcoin₂ y.1 (mem_support_of_mem_support_simulateQ_run _ _ _ hy)
  refine ⟨y.1, ⟨hcoin₁, y, hy, rfl, hyc, hyt, hylog⟩, ?_⟩
  -- The continuation from `s` replays its run from `y.2`.
  obtain ⟨z', hz'⟩ := support_nonempty ((simulateQ (deriveIdealImpl Dset)
    (simulateQ (deriveRestrictImpl enc p) (simulateQ deriveOverImpl (k y.1)))).run s)
  obtain ⟨e1, e2, e3, l', hl', hl''⟩ := deriveIdeal_run_replay _ hcoin₂' y.2 hz
    ⟨hc.trans hyc.symm, ht.trans hyt.symm⟩ s
    ⟨fun t v h => by rw [hyc] at h; exact h, fun x v h => by rw [hyt] at h; exact h⟩ hz'
  refine ⟨hcoin₂', z', hz', e1, e2, e3, fun e he => ?_⟩
  rw [hl'', List.mem_append] at he
  rcases he with he | he
  · exact he
  · exact hlog e (by rw [hl']; exact List.mem_append_right _ he)

/-- Each entry of a read-only vector of computations is read-only. -/
private theorem ReadOnlyAt.ofFnInOrder {α : Type} {s : DeriveState {x // p x}} :
    ∀ {n : ℕ} {f : Fin n → OracleComp (DeriveOverSpec X) α} {v : Vector α n},
      ReadOnlyAt enc p Dset s (HashSig.ofFnInOrder n f) v → ∀ i, ∃ a, ReadOnlyAt enc p Dset s (f i) a
  | 0, _, _, _, i => i.elim0
  | n + 1, f, v, h, i => by
    rw [HashSig.ofFnInOrder_succ] at h
    obtain ⟨head, hhead, h⟩ := h.of_bind
    obtain ⟨tail, htail, -⟩ := h.of_bind
    refine Fin.cases ⟨head, hhead⟩ (fun j => ?_) i
    exact ReadOnlyAt.ofFnInOrder htail j

/-- A read-only value stays read-only after each run of the ideal world. -/
theorem ReadOnlyAt.of_run {α β : Type} {s : DeriveState {x // p x}}
    {oa' : OracleComp (DeriveSpec {x // p x}) β} {z : β × DeriveState {x // p x}}
    (hz : z ∈ support ((simulateQ (deriveIdealImpl Dset) oa').run s))
    {oa : OracleComp (DeriveOverSpec X) α} {a : α} (h : ReadOnlyAt enc p Dset s oa a) :
    ReadOnlyAt enc p Dset z.2 oa a := by
  obtain ⟨l, hl⟩ := deriveIdeal_run_log _ s hz
  exact h.mono (deriveIdeal_run_extends _ s hz) fun e he => by
    rw [hl]
    exact List.mem_append_left _ he

/-- The output of a run with no coin call is read-only at its end state. -/
theorem readOnlyAt_of_mem_support {α : Type} {s : DeriveState {x // p x}}
    {oa : OracleComp (DeriveOverSpec X) α}
    (hcoin : IsQueryBoundP (simulateQ (deriveRestrictImpl enc p) (simulateQ deriveOverImpl oa))
      IsDeriveCoin 0) {z : α × DeriveState {x // p x}}
    (hz : z ∈ support ((simulateQ (deriveIdealImpl Dset) (simulateQ (deriveRestrictImpl enc p)
      (simulateQ deriveOverImpl oa))).run s)) : ReadOnlyAt enc p Dset z.2 oa z.1 := by
  obtain ⟨z', hz', e1, e2, e3, e4⟩ := deriveIdeal_run_rerun _ hcoin s hz
  exact ⟨hcoin, z', hz', e1, e2, e3, e4⟩

/-- A read-only dealer top tree also gives read-only threshold values at the chain start and
both masked positions because the row reads those values. -/
private theorem ReadOnlyAt.F_of_dealerTree (hash : Tsig.Hash C (OracleComp (DeriveOverSpec X)))
    {s : DeriveState {x // p x}} {publicParam : PublicParam} {seeds : C.Term → Seed} {gen : GenTree}
    (h : ReadOnlyAt enc p Dset s (dealerTree hash publicParam seeds .top) gen)
    (b : Fin (2 ^ LAYER_HEIGHT)) (l : Fin V) (mu : Fin CHAIN_LENGTH)
    (hmu : mu.val < CHAIN_LENGTH - 1) :
    ∃ f, ReadOnlyAt enc p Dset s (Tsig.F hash seeds (.chain .top (topKey b) l mu)) f := by
  unfold dealerTree at h
  obtain ⟨cpk, hcpk, -⟩ := h.of_bind
  obtain ⟨row, hrow⟩ := hcpk.ofFnInOrder b
  obtain ⟨r, hr⟩ := hrow.ofFnInOrder l
  unfold chainRowAt at hr
  obtain ⟨f₀, h₀, hr⟩ := hr.of_bind
  obtain ⟨f₁, h₁, hr⟩ := hr.of_bind
  obtain ⟨f₂, h₂, -⟩ := hr.of_bind
  match mu, hmu with
  | ⟨0, _⟩, _ => exact ⟨f₀, h₀⟩
  | ⟨1, _⟩, _ => exact ⟨f₁, h₁⟩
  | ⟨2, _⟩, _ => exact ⟨f₂, h₂⟩
  | ⟨n + 3, _⟩, hmu => exact absurd hmu (by simp only [CHAIN_LENGTH]; omega)

/-- A read-only `pure a` has the value `a`. -/
theorem ReadOnlyAt.pure_eq {α : Type} {s : DeriveState {x // p x}} {a c : α}
    (h : ReadOnlyAt enc p Dset s (pure a : OracleComp (DeriveOverSpec X) α) c) : a = c := by
  obtain ⟨-, z, hz, rfl, -⟩ := h
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  rw [hz]

/-- A read-only search of the dealer that finds the codeword `x` has a read-only digest of the
top signature of the bottom tree with the codeword `x`. -/
private theorem ReadOnlyAt.digest_of_dealerSearch (hash : Tsig.Hash C (OracleComp (DeriveOverSpec X)))
    {s : DeriveState {x // p x}} {st : Tsig.SignerState C} {b : Fin (2 ^ LAYER_HEIGHT)}
    {tree : Tsig.BottomTree} {ρ' : Digest} {r : Randomizer} {x : Vector (Fin CHAIN_LENGTH) V}
    (h : ReadOnlyAt enc p Dset s (dealerSearch hash st b tree ρ') (some (r, x))) :
    ∃ digest, ReadOnlyAt enc p Dset s (messageDigest hash.lanes st.dealer.publicParam .top (topKey b)
      tree.root.toArray tree.topSignature.randomizer) digest ∧ codeword? digest = some x := by
  unfold dealerSearch at h
  obtain ⟨ρ, -, h⟩ := h.of_bind
  by_cases hρ : ρ' = ρ
  · simp only [hρ, ↓reduceIte] at h
    obtain ⟨digest, hdigest, h⟩ := h.of_bind
    have hx := h.pure_eq
    rw [Option.map_eq_some_iff] at hx
    obtain ⟨x', hx', he⟩ := hx
    obtain ⟨-, rfl⟩ := Prod.mk.inj he
    exact ⟨digest, hdigest, hx'⟩
  · simp only [hρ, ↓reduceIte] at h
    exact absurd h.pure_eq (by simp)

/-- **The identity of the two targets at one opened point, in the ideal world.** With the top tree
of the dealer, a stored bottom tree `b`, the digest of its top signature with the codeword `x` and
the value `f` of `F` at the point, each read-only at one state, the chain value of the top
signature unmasks under the row of the top tree to `f`. -/
private theorem unmask_dealerTree_topSignature_readOnly (hash : Tsig.Hash C (OracleComp (DeriveOverSpec X)))
    (s : DeriveState {x // p x}) (publicParam : PublicParam) (seeds : C.Term → Seed)
    (top : Tsig.TopTree) (b : Fin (2 ^ LAYER_HEIGHT)) {gen : GenTree} {tree : Tsig.BottomTree}
    {digest : Digest} {x : Vector (Fin CHAIN_LENGTH) V} {l : Fin V} {f : Digest}
    (hgen : ReadOnlyAt enc p Dset s (dealerTree hash publicParam seeds .top) gen)
    (htree : ReadOnlyAt enc p Dset s (Tsig.bottomTree hash publicParam seeds top b) (some tree))
    (hdigest : ReadOnlyAt enc p Dset s (messageDigest hash.lanes publicParam .top (topKey b)
      tree.root.toArray tree.topSignature.randomizer) digest) (hx : codeword? digest = some x)
    (hf : ReadOnlyAt enc p Dset s (Tsig.F hash seeds (.chain .top (topKey b) l x[l])) f)
    (hl : x[l].val < CHAIN_LENGTH - 1) :
    Tsig.unmask gen.cpk[b][l] x[l] tree.topSignature.chainValues[l] = f := by
  have key := unmask_dealerTree_topSignature_map (fun oa => readAt enc p s oa)
    (fun b => by simp [readAt]) (fun x g => by simp [readAt]) hash publicParam seeds top b
    (readAt_of_readOnlyAt htree) (by rw [readAt_of_readOnlyAt hdigest]; exact hx) l hl
  rw [readAt_of_readOnlyAt hgen, readAt_of_readOnlyAt hf] at key
  exact key

/-- **One opened point of `topSignRound2` in the ideal world.** With the top tree of the dealer, a
stored bottom tree `b` and a search of the dealer that finds the codeword `x`, each read-only at one
state, each run of `dealerTarget` at an opened point gives the value `signatureTarget` from the top
tree and keeps the byte cache, the table and the set of logged inputs. -/
private theorem dealerTarget_mem_support_readOnly (hash : Tsig.Hash C (OracleComp (DeriveOverSpec X)))
    (s : DeriveState {x // p x}) (st : Tsig.SignerState C) (b : Fin (2 ^ LAYER_HEIGHT))
    {gen : GenTree} {tree : Tsig.BottomTree} {ρ' : Digest} {r : Randomizer}
    {x : Vector (Fin CHAIN_LENGTH) V} {l : Fin V}
    (hgen : ReadOnlyAt enc p Dset s (dealerTree hash st.dealer.publicParam st.dealer.seeds .top) gen)
    (htree : ReadOnlyAt enc p Dset s
      (Tsig.bottomTree hash st.dealer.publicParam st.dealer.seeds st.dealer.top b) (some tree))
    (hsearch : ReadOnlyAt enc p Dset s (dealerSearch hash st b tree ρ') (some (r, x)))
    (hl : x[l].val < CHAIN_LENGTH - 1) {z : Digest × DeriveState {x // p x}}
    (hz : z ∈ support ((simulateQ (deriveIdealImpl Dset) (simulateQ (deriveRestrictImpl enc p)
      (simulateQ deriveOverImpl (dealerTarget hash st b tree (.chain .top (topKey b) l x[l]))))).run s)) :
    z.1 = Tsig.unmask gen.cpk[b][l] x[l] tree.topSignature.chainValues[l] ∧ LogEquiv s z.2 := by
  obtain ⟨digest, hdigest, hx⟩ := hsearch.digest_of_dealerSearch hash
  obtain ⟨f, hf⟩ := hgen.F_of_dealerTree hash b l x[l] hl
  obtain ⟨hz1, hlog⟩ := hf.mem_support hz
  have key := unmask_dealerTree_topSignature_readOnly hash s st.dealer.publicParam st.dealer.seeds
    st.dealer.top b hgen htree hdigest hx hf hl
  exact ⟨hz1.trans key.symm, hlog⟩

open OracleComp.ProgramLogic.Relational in
/-- **The coupling of the two targets at one opened point.** From two states with one byte cache,
one table and one set of logged inputs, under the read-only values of
`dealerTarget_mem_support_readOnly` at the first state, the runs of `dealerTarget` and of
`signatureTarget` have one output and end in two such states. -/
private theorem dealerTarget_relTriple_signatureTarget (hash : Tsig.Hash C (OracleComp (DeriveOverSpec X)))
    (s₁ s₂ : DeriveState {x // p x}) (hs : LogEquiv s₁ s₂) (st : Tsig.SignerState C)
    (b : Fin (2 ^ LAYER_HEIGHT)) {gen : GenTree} {tree : Tsig.BottomTree} {ρ' : Digest}
    {r : Randomizer} {x : Vector (Fin CHAIN_LENGTH) V} {l : Fin V}
    (hgen : ReadOnlyAt enc p Dset s₁ (dealerTree hash st.dealer.publicParam st.dealer.seeds .top) gen)
    (htree : ReadOnlyAt enc p Dset s₁
      (Tsig.bottomTree hash st.dealer.publicParam st.dealer.seeds st.dealer.top b) (some tree))
    (hsearch : ReadOnlyAt enc p Dset s₁ (dealerSearch hash st b tree ρ') (some (r, x)))
    (hl : x[l].val < CHAIN_LENGTH - 1) :
    RelTriple
      ((simulateQ (deriveIdealImpl Dset) (simulateQ (deriveRestrictImpl enc p)
        (simulateQ deriveOverImpl (dealerTarget hash st b tree (.chain .top (topKey b) l x[l]))))).run s₁)
      ((simulateQ (deriveIdealImpl Dset) (simulateQ (deriveRestrictImpl enc p)
        (simulateQ deriveOverImpl (signatureTarget hash gen st b tree (.chain .top (topKey b) l x[l]))))).run s₂)
      (fun z₁ z₂ => z₁.1 = z₂.1 ∧ LogEquiv z₁.2 z₂.2) := by
  simp only [signatureTarget, simulateQ_pure, StateT.run_pure]
  refine relTriple_post_mono (relTriple_prod
    (P := fun z => z.1 = Tsig.unmask gen.cpk[b][l] x[l] tree.topSignature.chainValues[l] ∧ LogEquiv s₁ z.2)
    (Q := fun z => z = (Tsig.unmask gen.cpk[b][l] x[l] tree.topSignature.chainValues[l], s₂))
    (fun z hz => dealerTarget_mem_support_readOnly hash s₁ st b hgen htree hsearch hl hz)
    (fun z hz => by simpa using hz)) ?_
  rintro z₁ z₂ ⟨⟨h1, h2⟩, rfl⟩
  obtain ⟨c, t, e⟩ := h2
  obtain ⟨c', t', e'⟩ := hs
  exact ⟨h1, c.symm.trans c', t.symm.trans t', fun a => (e a).symm.trans (e' a)⟩

open OracleComp.ProgramLogic.Relational in
/-- The coupling of the parts of `idealTopPart` with the two targets at a randomizer point, where
both targets are `F`. -/
private theorem idealTopPart_relTriple_randomizer (hash : Tsig.Hash C (OracleComp (DeriveOverSpec X)))
    (D : Coalition C) (pads : CellPadIndex C → Digest) (s₁ s₂ : DeriveState {x // p x})
    (hs : LogEquiv s₁ s₂) (gen : GenTree) (st : Tsig.SignerState C) (i : C.Party) (J : C.Quorum)
    (b : Fin (2 ^ LAYER_HEIGHT)) (tree : Tsig.BottomTree) (layer : Layer) (e : UInt32) :
    RelTriple
      ((simulateQ (deriveIdealImpl Dset) (simulateQ (deriveRestrictImpl enc p) (simulateQ deriveOverImpl
        (idealTopPart hash D pads (dealerTarget hash) st i J b tree (.randomizer layer e))))).run s₁)
      ((simulateQ (deriveIdealImpl Dset) (simulateQ (deriveRestrictImpl enc p) (simulateQ deriveOverImpl
        (idealTopPart hash D pads (signatureTarget hash gen) st i J b tree (.randomizer layer e))))).run s₂)
      (fun z₁ z₂ => z₁.1 = z₂.1 ∧ LogEquiv z₁.2 z₂.2) :=
  deriveIdeal_relTriple_logEquiv _ s₁ s₂ hs

open OracleComp.ProgramLogic.Relational in
/-- The coupling of the parts of `idealTopPart` with the two targets at an opened chain point,
under the read-only values of `dealerTarget_relTriple_signatureTarget`. -/
private theorem idealTopPart_relTriple_chain (hash : Tsig.Hash C (OracleComp (DeriveOverSpec X)))
    (D : Coalition C) (pads : CellPadIndex C → Digest) (s₁ s₂ : DeriveState {x // p x})
    (hs : LogEquiv s₁ s₂) (st : Tsig.SignerState C) (i : C.Party) (J : C.Quorum)
    (b : Fin (2 ^ LAYER_HEIGHT)) {gen : GenTree} {tree : Tsig.BottomTree} {ρ' : Digest}
    {r : Randomizer} {x : Vector (Fin CHAIN_LENGTH) V} {l : Fin V}
    (hgen : ReadOnlyAt enc p Dset s₁ (dealerTree hash st.dealer.publicParam st.dealer.seeds .top) gen)
    (htree : ReadOnlyAt enc p Dset s₁
      (Tsig.bottomTree hash st.dealer.publicParam st.dealer.seeds st.dealer.top b) (some tree))
    (hsearch : ReadOnlyAt enc p Dset s₁ (dealerSearch hash st b tree ρ') (some (r, x)))
    (hl : x[l].val < CHAIN_LENGTH - 1) :
    RelTriple
      ((simulateQ (deriveIdealImpl Dset) (simulateQ (deriveRestrictImpl enc p) (simulateQ deriveOverImpl
        (idealTopPart hash D pads (dealerTarget hash) st i J b tree
          (.chain .top (topKey b) l x[l]))))).run s₁)
      ((simulateQ (deriveIdealImpl Dset) (simulateQ (deriveRestrictImpl enc p) (simulateQ deriveOverImpl
        (idealTopPart hash D pads (signatureTarget hash gen) st i J b tree
          (.chain .top (topKey b) l x[l]))))).run s₂)
      (fun z₁ z₂ => z₁.1 = z₂.1 ∧ LogEquiv z₁.2 z₂.2) := by
  simp only [idealTopPart, simulateQ_bind, StateT.run_bind]
  refine relTriple_bind
    (dealerTarget_relTriple_signatureTarget hash s₁ s₂ hs st b hgen htree hsearch hl) fun z₁ z₂ h => ?_
  rw [h.1]
  exact deriveIdeal_relTriple_logEquiv _ _ _ h.2

open OracleComp.ProgramLogic.Relational in
/-- **The coupling of round 2 with the two targets.** From two states with one byte cache, one
table and one set of logged inputs, with the top tree of the dealer and the stored bottom tree `b`
read-only at the first state and a search with no coin call, `topSignRound2` with the parts from
`dealerTarget` and from `signatureTarget` has one output and ends in two such states. -/
private theorem topSignRound2_relTriple (hash : Tsig.Hash C (OracleComp (DeriveOverSpec X)))
    (hcoin : ∀ st b tree ρ', IsQueryBoundP (simulateQ (deriveRestrictImpl enc p)
      (simulateQ deriveOverImpl (dealerSearch hash st b tree ρ'))) IsDeriveCoin 0)
    (D : Coalition C) (pads : CellPadIndex C → Digest) (s₁ s₂ : DeriveState {x // p x})
    (hs : LogEquiv s₁ s₂) (st : Tsig.SignerState C) (i : C.Party) (J : C.Quorum)
    (b : Fin (2 ^ LAYER_HEIGHT)) {gen : GenTree} {tree : Tsig.BottomTree} (top : GenTree)
    (parts : C.Party → Digest)
    (hgen : ReadOnlyAt enc p Dset s₁ (dealerTree hash st.dealer.publicParam st.dealer.seeds .top) gen)
    (htree : ReadOnlyAt enc p Dset s₁
      (Tsig.bottomTree hash st.dealer.publicParam st.dealer.seeds st.dealer.top b) (some tree)) :
    RelTriple
      ((simulateQ (deriveIdealImpl Dset) (simulateQ (deriveRestrictImpl enc p) (simulateQ deriveOverImpl
        (topSignRound2 hash (idealTopPart hash D pads (dealerTarget hash) st i J b tree)
          (dealerSearch hash st b tree) st.dealer.publicParam J i top b parts)))).run s₁)
      ((simulateQ (deriveIdealImpl Dset) (simulateQ (deriveRestrictImpl enc p) (simulateQ deriveOverImpl
        (topSignRound2 hash (idealTopPart hash D pads (signatureTarget hash gen) st i J b tree)
          (dealerSearch hash st b tree) st.dealer.publicParam J i top b parts)))).run s₂)
      (fun z₁ z₂ => z₁.1 = z₂.1 ∧ LogEquiv z₁.2 z₂.2) := by
  unfold topSignRound2
  simp only [simulateQ_bind, StateT.run_bind]
  refine relTriple_bind (relTriple_and_support (idealTopPart_relTriple_randomizer hash D pads s₁ s₂ hs
    gen st i J b tree .top (topKey b))) fun z₁ z₂ hz => ?_
  obtain ⟨⟨e₁, e₂⟩, hz₁, -⟩ := hz
  rw [e₁]
  refine relTriple_bind (relTriple_and_support (deriveIdeal_relTriple_logEquiv _ _ _ e₂))
    fun w₁ w₂ hw => ?_
  obtain ⟨⟨f₁, f₂⟩, hw₁, -⟩ := hw
  rw [f₁]
  split_ifs
  · simp only [simulateQ_pure, StateT.run_pure]
    exact relTriple_pure_pure ⟨rfl, f₂⟩
  · simp only [simulateQ_bind, StateT.run_bind]
    refine relTriple_bind (relTriple_and_support (deriveIdeal_relTriple_logEquiv _ _ _ f₂))
      fun y₁ y₂ hy => ?_
    obtain ⟨⟨g₁, g₂⟩, hy₁, -⟩ := hy
    have hsearch := readOnlyAt_of_mem_support (hcoin _ _ _ _) hy₁
    rw [g₁] at hsearch ⊢
    rcases hres : y₂.1 with _ | ⟨r, x⟩
    · simp only [simulateQ_pure, StateT.run_pure]
      exact relTriple_pure_pure ⟨rfl, g₂⟩
    · rw [hres] at hsearch
      have hgen' := (hgen.of_run hz₁).of_run hw₁ |>.of_run hy₁
      have htree' := (htree.of_run hz₁).of_run hw₁ |>.of_run hy₁
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
        EthLib.Cryptography.HashSig.ofFnInOrder_map_monad (simulateQ deriveOverImpl)
          (simulateQ_pure _) (simulateQ_bind _),
        EthLib.Cryptography.HashSig.ofFnInOrder_map_monad (simulateQ (deriveRestrictImpl enc p))
          (simulateQ_pure _) (simulateQ_bind _)]
      refine relTriple_bind (ofFnInOrder_relTriple_logEquiv
        (fun s => ReadOnlyAt enc p Dset s (dealerTree hash st.dealer.publicParam st.dealer.seeds .top) gen ∧
          ReadOnlyAt enc p Dset s
            (Tsig.bottomTree hash st.dealer.publicParam st.dealer.seeds st.dealer.top b) (some tree) ∧
          ReadOnlyAt enc p Dset s (dealerSearch hash st b tree _) (some (r, x)))
        (fun oa s z h hz => ⟨h.1.of_run hz, h.2.1.of_run hz, h.2.2.of_run hz⟩) _ _
        (fun l t₁ t₂ hI ht => ?_) _ _ ⟨hgen', htree', hsearch⟩ g₂) fun v₁ v₂ hv => ?_
      · split
        · simp only [simulateQ_map, StateT.run_map]
          exact relTriple_map (relTriple_post_mono (idealTopPart_relTriple_chain hash D pads t₁ t₂ ht st
            i J b hI.1 hI.2.1 hI.2.2 (by assumption)) fun _ _ h => ⟨by rw [h.1], h.2⟩)
        · simp only [simulateQ_pure, StateT.run_pure]
          exact relTriple_pure_pure ⟨rfl, ht⟩
      · rw [hv.1]
        exact relTriple_pure_pure ⟨rfl, hv.2⟩

/-- **The stored bottom trees stay read-only.** A run of `Tsig.bottomOnce` keeps the dealer, keeps
each stored bottom tree read-only, stores its output, and stores it read-only when the tree has no
coin call. -/
private theorem bottomOnce_readOnly (hash : Tsig.Hash C (OracleComp (DeriveOverSpec X)))
    (st : Tsig.SignerState C)
    (hcoin : ∀ b, IsQueryBoundP (simulateQ (deriveRestrictImpl enc p) (simulateQ deriveOverImpl
      (Tsig.bottomTree hash st.dealer.publicParam st.dealer.seeds st.dealer.top b))) IsDeriveCoin 0)
    (b : Fin (2 ^ LAYER_HEIGHT)) (s : DeriveState {x // p x})
    (hinv : ∀ b' t, st.trees b' = some (some t) → ReadOnlyAt enc p Dset s
      (Tsig.bottomTree hash st.dealer.publicParam st.dealer.seeds st.dealer.top b') (some t))
    {z : (Option Tsig.BottomTree × Tsig.SignerState C) × DeriveState {x // p x}}
    (hz : z ∈ support ((simulateQ (deriveIdealImpl Dset) (simulateQ (deriveRestrictImpl enc p)
      (simulateQ deriveOverImpl (Tsig.bottomOnce hash st b)))).run s)) :
    z.1.2.dealer = st.dealer ∧ z.1.2.trees b = some z.1.1 ∧
      ∀ b' t, z.1.2.trees b' = some (some t) → ReadOnlyAt enc p Dset z.2
        (Tsig.bottomTree hash st.dealer.publicParam st.dealer.seeds st.dealer.top b') (some t) := by
  unfold Tsig.bottomOnce at hz
  cases h : st.trees b with
  | some t =>
    simp only [h, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨rfl, h, hinv⟩
  | none =>
    simp only [h, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    refine ⟨rfl, by simp, fun b' t ht => ?_⟩
    by_cases hb : b' = b
    · subst hb
      simp only [Function.update_self, Option.some.injEq] at ht
      rw [← ht]
      exact readOnlyAt_of_mem_support (hcoin b') hy
    · simp only [Function.update_of_ne hb] at ht
      exact (hinv b' t ht).of_run hy

open OracleComp.ProgramLogic.Relational in
/-- The coupling of `bindingEventOver` with the parts from the two targets, which call the parts
only at a randomizer point. -/
private theorem bindingEventOver_relTriple (hash : Tsig.Hash C (OracleComp (DeriveOverSpec X)))
    (D : Coalition C) (pads : CellPadIndex C → Digest) (s₁ s₂ : DeriveState {x // p x})
    (hs : LogEquiv s₁ s₂) (gen : GenTree) (st : Tsig.SignerState C) (i : C.Party) (J : C.Quorum)
    (b : Fin (2 ^ LAYER_HEIGHT)) (tree : Tsig.BottomTree) (publicParam : PublicParam) (top : GenTree)
    (parts : C.Party → Digest) (ρ : Digest) :
    RelTriple
      ((simulateQ (deriveIdealImpl Dset) (simulateQ (deriveRestrictImpl enc p) (simulateQ deriveOverImpl
        (bindingEventOver hash (idealTopPart hash D pads (dealerTarget hash) st i J b tree)
          publicParam J i top b parts ρ)))).run s₁)
      ((simulateQ (deriveIdealImpl Dset) (simulateQ (deriveRestrictImpl enc p) (simulateQ deriveOverImpl
        (bindingEventOver hash (idealTopPart hash D pads (signatureTarget hash gen) st i J b tree)
          publicParam J i top b parts ρ)))).run s₂)
      (fun z₁ z₂ => z₁.1 = z₂.1 ∧ LogEquiv z₁.2 z₂.2) := by
  unfold bindingEventOver
  simp only [simulateQ_bind, StateT.run_bind]
  refine relTriple_bind (idealTopPart_relTriple_randomizer hash D pads s₁ s₂ hs gen st i J b tree
    .top (topKey b)) fun z₁ z₂ hz => ?_
  rw [hz.1]
  have key := deriveIdeal_relTriple_logEquiv (Dset := Dset) (simulateQ (deriveRestrictImpl enc p)
    (simulateQ deriveOverImpl (do
      let c ← commitmentAt hash publicParam .top (topKey b) (Tsig.combine J (Function.update parts i z₂.1))
      pure (decide (c = top.commitments[b] ∧ Tsig.combine J (Function.update parts i z₂.1) ≠ ρ)))))
    _ _ hz.2
  simpa only [simulateQ_bind, StateT.run_bind] using key

open OracleComp.ProgramLogic.Relational in
/-- **Answer coupling** relates the dealer and signature targets on states with common caches
and logged inputs. Both answers preserve the dealer and its read-only trees and give equal
outputs. -/
private theorem topFlagAnswerOver_relTriple (hash : Tsig.Hash C (OracleComp (DeriveOverSpec X)))
    (hsearch : ∀ st b tree ρ', IsQueryBoundP (simulateQ (deriveRestrictImpl enc p)
      (simulateQ deriveOverImpl (dealerSearch hash st b tree ρ'))) IsDeriveCoin 0)
    (htree : ∀ publicParam seeds top b, IsQueryBoundP (simulateQ (deriveRestrictImpl enc p)
      (simulateQ deriveOverImpl (Tsig.bottomTree hash publicParam seeds top b))) IsDeriveCoin 0)
    (D : Coalition C) (pads : CellPadIndex C → Digest) (gen top : GenTree)
    (s₁ s₂ : DeriveState {x // p x}) (hs : LogEquiv s₁ s₂) (st : Tsig.SignerState C)
    (hgen : ReadOnlyAt enc p Dset s₁ (dealerTree hash st.dealer.publicParam st.dealer.seeds .top) gen)
    (hinv : ∀ b t, st.trees b = some (some t) → ReadOnlyAt enc p Dset s₁
      (Tsig.bottomTree hash st.dealer.publicParam st.dealer.seeds st.dealer.top b) (some t))
    (request : TopRequest C) :
    RelTriple
      ((simulateQ (deriveIdealImpl Dset) (simulateQ (deriveRestrictImpl enc p) (simulateQ deriveOverImpl
        (topFlagAnswerOver hash D (idealTopPart hash D pads (dealerTarget hash)) (dealerSearch hash)
          top st request)))).run s₁)
      ((simulateQ (deriveIdealImpl Dset) (simulateQ (deriveRestrictImpl enc p) (simulateQ deriveOverImpl
        (topFlagAnswerOver hash D (idealTopPart hash D pads (signatureTarget hash gen))
          (dealerSearch hash) top st request)))).run s₂)
      (fun z₁ z₂ => z₁.1 = z₂.1 ∧ LogEquiv z₁.2 z₂.2 ∧ z₁.1.2.dealer = st.dealer ∧
        ReadOnlyAt enc p Dset z₁.2 (dealerTree hash st.dealer.publicParam st.dealer.seeds .top) gen ∧
        ∀ b t, z₁.1.2.trees b = some (some t) → ReadOnlyAt enc p Dset z₁.2
          (Tsig.bottomTree hash st.dealer.publicParam st.dealer.seeds st.dealer.top b) (some t)) := by
  cases request with
  | round1 i J b =>
    simp only [topFlagAnswerOver, topAnswerWith, simulateQ_map, StateT.run_map]
    refine relTriple_map ?_
    split_ifs
    · simp only [simulateQ_pure, StateT.run_pure]
      exact relTriple_pure_pure ⟨rfl, hs, rfl, hgen, hinv⟩
    · simp only [simulateQ_bind, StateT.run_bind]
      refine relTriple_bind (relTriple_and_support (deriveIdeal_relTriple_logEquiv _ s₁ s₂ hs))
        fun y₁ y₂ hy => ?_
      obtain ⟨⟨e₁, e₂⟩, hy₁, -⟩ := hy
      obtain ⟨hdealer, -, hinv'⟩ := bottomOnce_readOnly hash st (fun b => htree _ _ _ b) b s₁ hinv hy₁
      have hgen' := hgen.of_run hy₁
      rw [← e₁]
      rcases y₁ with ⟨⟨_ | tree, st'⟩, t₁⟩
      · simp only [simulateQ_pure, StateT.run_pure]
        exact relTriple_pure_pure ⟨rfl, e₂, hdealer, hgen', hinv'⟩
      · simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure]
        refine relTriple_bind (relTriple_and_support (idealTopPart_relTriple_randomizer hash D pads
          _ _ e₂ gen st' i J b tree .top (topKey b))) fun w₁ w₂ hw => ?_
        obtain ⟨⟨f₁, f₂⟩, hw₁, -⟩ := hw
        rw [← f₁]
        exact relTriple_pure_pure ⟨rfl, f₂, hdealer, hgen'.of_run hw₁,
          fun b' t ht => (hinv' b' t ht).of_run hw₁⟩
  | round2 i J b parts =>
    simp only [topFlagAnswerOver]
    split_ifs
    · simp only [simulateQ_pure, StateT.run_pure]
      exact relTriple_pure_pure ⟨rfl, hs, rfl, hgen, hinv⟩
    · simp only [simulateQ_bind, StateT.run_bind]
      refine relTriple_bind (relTriple_and_support (deriveIdeal_relTriple_logEquiv _ s₁ s₂ hs))
        fun y₁ y₂ hy => ?_
      obtain ⟨⟨e₁, e₂⟩, hy₁, -⟩ := hy
      obtain ⟨hdealer, hstored, hinv'⟩ :=
        bottomOnce_readOnly hash st (fun b => htree _ _ _ b) b s₁ hinv hy₁
      have hgen' := hgen.of_run hy₁
      rw [← e₁]
      rcases y₁ with ⟨⟨_ | tree, st'⟩, t₁⟩
      · simp only [simulateQ_pure, StateT.run_pure]
        exact relTriple_pure_pure ⟨rfl, e₂, hdealer, hgen', hinv'⟩
      · dsimp only at hdealer hstored hinv' hgen' e₂ hy₁ ⊢
        simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure]
        refine relTriple_bind (relTriple_and_support (deriveIdeal_relTriple_logEquiv _ _ _ e₂))
          fun w₁ w₂ hw => ?_
        obtain ⟨⟨f₁, f₂⟩, hw₁, -⟩ := hw
        rw [← f₁]
        refine relTriple_bind (relTriple_and_support (bindingEventOver_relTriple hash D pads _ _ f₂
          gen st' i J b tree _ top parts _)) fun v₁ v₂ hv => ?_
        obtain ⟨⟨g₁, g₂⟩, hv₁, -⟩ := hv
        rw [← g₁]
        have hgen₂ : ReadOnlyAt enc p Dset v₁.2
            (dealerTree hash st'.dealer.publicParam st'.dealer.seeds .top) gen := by
          rw [hdealer]
          exact (hgen'.of_run hw₁).of_run hv₁
        have htree₂ : ReadOnlyAt enc p Dset v₁.2
            (Tsig.bottomTree hash st'.dealer.publicParam st'.dealer.seeds st'.dealer.top b)
              (some tree) := by
          rw [hdealer]
          exact ((hinv' b tree hstored).of_run hw₁).of_run hv₁
        refine relTriple_bind (relTriple_and_support (topSignRound2_relTriple hash hsearch D pads _ _ g₂
          st' i J b top parts hgen₂ htree₂)) fun u₁ u₂ hu => ?_
        obtain ⟨⟨h₁, h₂⟩, hu₁, -⟩ := hu
        rw [← h₁]
        exact relTriple_pure_pure ⟨rfl, h₂, hdealer, ((hgen'.of_run hw₁).of_run hv₁).of_run hu₁,
          fun b' t ht => (((hinv' b' t ht).of_run hw₁).of_run hv₁).of_run hu₁⟩

/-- **The operators keep the stored bottom trees read-only.** A run of `Tsig.answer` keeps the
dealer and stores only read-only bottom trees, when each bottom tree has no coin call. -/
private theorem answer_readOnly (hash : Tsig.Hash C (OracleComp (DeriveOverSpec X)))
    (st : Tsig.SignerState C)
    (htree : ∀ b, IsQueryBoundP (simulateQ (deriveRestrictImpl enc p) (simulateQ deriveOverImpl
      (Tsig.bottomTree hash st.dealer.publicParam st.dealer.seeds st.dealer.top b))) IsDeriveCoin 0)
    (request : Tsig.Request C) (s : DeriveState {x // p x})
    (hinv : ∀ b t, st.trees b = some (some t) → ReadOnlyAt enc p Dset s
      (Tsig.bottomTree hash st.dealer.publicParam st.dealer.seeds st.dealer.top b) (some t))
    {z : (Tsig.OperatorSpec C request × Tsig.SignerState C) × DeriveState {x // p x}}
    (hz : z ∈ support ((simulateQ (deriveIdealImpl Dset) (simulateQ (deriveRestrictImpl enc p)
      (simulateQ deriveOverImpl (Tsig.answer hash st request)))).run s)) :
    z.1.2.dealer = st.dealer ∧ ∀ b t, z.1.2.trees b = some (some t) → ReadOnlyAt enc p Dset z.2
      (Tsig.bottomTree hash st.dealer.publicParam st.dealer.seeds st.dealer.top b) (some t) := by
  cases request with
  | corrupt i =>
    simp only [Tsig.answer] at hz
    split_ifs at hz <;>
    · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨rfl, hinv⟩
  | tree b =>
    simp only [Tsig.answer, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    obtain ⟨hdealer, -, hinv'⟩ := bottomOnce_readOnly hash st htree b s hinv hy
    rcases y with ⟨⟨_ | tree, st'⟩, t₁⟩
    · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨hdealer, hinv'⟩
    · simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
        StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact ⟨hdealer, fun b' t ht => (hinv' b' t ht).of_run hw⟩
  | round1 i J leafIndex message =>
    simp only [Tsig.answer] at hz
    split_ifs at hz
    · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨rfl, hinv⟩
    · simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
        StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact ⟨rfl, fun b' t ht => (hinv b' t ht).of_run hw⟩
  | round2 i J leafIndex message parts =>
    simp only [Tsig.answer] at hz
    split_ifs at hz
    · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨rfl, hinv⟩
    · simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨y, hy, hz⟩ := hz
      obtain ⟨hdealer, -, hinv'⟩ := bottomOnce_readOnly hash st htree _ s hinv hy
      rcases y with ⟨⟨_ | tree, st'⟩, t₁⟩
      · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact ⟨hdealer, hinv'⟩
      · simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
          StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨w, hw, v, hv, rfl⟩ := hz
        exact ⟨hdealer, fun b' t ht => ((hinv' b' t ht).of_run hw).of_run hv⟩

/-- The operators of the static game keep the stored bottom trees read-only. -/
private theorem staticOperators_readOnly (hash : Tsig.Hash C (OracleComp (DeriveOverSpec X)))
    (st : Tsig.SignerState C)
    (htree : ∀ b, IsQueryBoundP (simulateQ (deriveRestrictImpl enc p) (simulateQ deriveOverImpl
      (Tsig.bottomTree hash st.dealer.publicParam st.dealer.seeds st.dealer.top b))) IsDeriveCoin 0)
    (request : Tsig.Request C) (s : DeriveState {x // p x})
    (hinv : ∀ b t, st.trees b = some (some t) → ReadOnlyAt enc p Dset s
      (Tsig.bottomTree hash st.dealer.publicParam st.dealer.seeds st.dealer.top b) (some t))
    {z : ((Tsig.OperatorSpec C request × Tsig.SignerState C) × QueryLog (Tsig.OperatorSpec C)) ×
      DeriveState {x // p x}}
    (hz : z ∈ support ((simulateQ (deriveIdealImpl Dset) (simulateQ (deriveRestrictImpl enc p)
      (simulateQ deriveOverImpl ((staticOperators hash request).run st).run))).run s)) :
    z.1.1.2.dealer = st.dealer ∧ ∀ b t, z.1.1.2.trees b = some (some t) → ReadOnlyAt enc p Dset z.2
      (Tsig.bottomTree hash st.dealer.publicParam st.dealer.seeds st.dealer.top b) (some t) := by
  rcases request with i | b | ⟨i, J, leafIndex, message⟩ | ⟨i, J, leafIndex, message, parts⟩
  · simp [staticOperators] at hz
    subst hz
    exact ⟨rfl, hinv⟩
  all_goals
    simp only [staticOperators, Tsig.operatorOracle, Tsig.scheme, StateT.run_mk, WriterT.run_mk,
      simulateQ_map, StateT.run_map, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact answer_readOnly hash st htree _ s hinv hy

omit [DecidableEq X] in
/-- The corruption of the coalition keeps the dealer and the stored bottom trees. -/
theorem corruptCoalition_trees (hash : Tsig.Hash C (OracleComp (DeriveOverSpec X)))
    (D : Coalition C) (st : Tsig.SignerState C)
    {z : ((C.Party → Option (Tsig.Keys C)) × Tsig.SignerState C) × QueryLog (Tsig.OperatorSpec C)}
    (hz : z ∈ support ((corruptCoalition hash D).run st).run) :
    z.1.2.dealer = st.dealer ∧ z.1.2.trees = st.trees := by
  have key : ∀ (g : C.Party → GameM (HashSpec + (X →ₒ HashOutput)) C (Option (Tsig.Keys C))),
      (∀ i st, ∀ y ∈ support ((g i).run st).run, y.1.2.dealer = st.dealer ∧ y.1.2.trees = st.trees) →
      ∀ (l : List C.Party) (st : Tsig.SignerState C), ∀ z ∈ support ((l.mapM g).run st).run,
        z.1.2.dealer = st.dealer ∧ z.1.2.trees = st.trees := by
    intro g hg l
    induction l with
    | nil =>
      intro st z hz
      simp only [List.mapM_nil, StateT.run_pure, WriterT.run_pure', support_pure,
        Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨rfl, rfl⟩
    | cons i l ih =>
      intro st z hz
      simp only [List.mapM_cons, StateT.run_bind, WriterT.run_bind', support_bind, support_map,
        Set.mem_iUnion, Set.mem_image, StateT.run_pure, WriterT.run_pure', support_pure,
        Set.mem_singleton_iff] at hz
      obtain ⟨y, hy, x, ⟨v, hv, x₁, rfl, rfl⟩, rfl⟩ := hz
      obtain ⟨e₁, e₂⟩ := ih _ v hv
      obtain ⟨f₁, f₂⟩ := hg i st y hy
      exact ⟨e₁.trans f₁, e₂.trans f₂⟩
  unfold corruptCoalition at hz
  simp only [StateT.run_bind, WriterT.run_bind', support_bind, support_map, Set.mem_iUnion,
    Set.mem_image, StateT.run_pure, WriterT.run_pure', support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨y, hy, x, ⟨x₁, rfl, rfl⟩, rfl⟩ := hz
  refine key _ (fun i st y hy => ?_) _ st y hy
  beta_reduce at hy
  by_cases h : i ∈ D.1
  · simp only [h, ↓reduceIte, Tsig.operatorOracle, Tsig.scheme, Tsig.answer] at hy
    dsimp only [StateT.run, StateT.mk, WriterT.run, WriterT.mk] at hy
    split_ifs at hy <;>
    · simp only [map_pure] at hy
      subst hy
      exact ⟨rfl, rfl⟩
  · simp only [h, ↓reduceIte, StateT.run_pure, WriterT.run_pure', support_pure,
      Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨rfl, rfl⟩

variable (enc p Dset) in
/-- **The relation of the two runs of the replay.** Two states with one byte cache, one table and
one set of logged inputs, an operator state on the dealer `dealer`, and the top tree `gen` of the dealer
and each stored bottom tree read-only at the first state. -/
private abbrev ReplayRel (hash : Tsig.Hash C (OracleComp (DeriveOverSpec X))) (gen : GenTree)
    (dealer : Tsig.Dealer C) (st : Tsig.SignerState C) (q₁ q₂ : DeriveState {x // p x}) : Prop :=
  LogEquiv q₁ q₂ ∧ st.dealer = dealer ∧
    ReadOnlyAt enc p Dset q₁ (dealerTree hash dealer.publicParam dealer.seeds .top) gen ∧
    ∀ b t, st.trees b = some (some t) → ReadOnlyAt enc p Dset q₁
      (Tsig.bottomTree hash dealer.publicParam dealer.seeds dealer.top b) (some t)

open OracleComp.ProgramLogic.Relational in
/-- **The coupling of one step of the forger with the two targets.** Each call of the forger, to
the hash, to the operators or to the top sessions with the parts from `dealerTarget` and from
`signatureTarget`, has one output and keeps `ReplayRel`. -/
private theorem callImplOver_relTriple (hash : Tsig.Hash C (OracleComp (DeriveOverSpec X)))
    (hsearch : ∀ st b tree ρ', IsQueryBoundP (simulateQ (deriveRestrictImpl enc p)
      (simulateQ deriveOverImpl (dealerSearch hash st b tree ρ'))) IsDeriveCoin 0)
    (htree : ∀ publicParam seeds top b, IsQueryBoundP (simulateQ (deriveRestrictImpl enc p)
      (simulateQ deriveOverImpl (Tsig.bottomTree hash publicParam seeds top b))) IsDeriveCoin 0)
    (D : Coalition C) (forgerHash : QueryImpl (unifSpec + HashSpec) (OracleComp (DeriveOverSpec X)))
    (pads : CellPadIndex C → Digest) (gen top : GenTree) (dealer : Tsig.Dealer C)
    (t : ((unifSpec + HashSpec) + (Tsig.OperatorSpec C + TopSessionSpec C)).Domain)
    (f : List (unifSpec + HashSpec).Domain × Bool) (st : Tsig.SignerState C)
    (q₁ q₂ : DeriveState {x // p x}) (h : ReplayRel enc p Dset hash gen dealer st q₁ q₂) :
    RelTriple
      ((simulateQ ((deriveIdealImpl Dset ∘ₛ deriveRestrictImpl enc p) ∘ₛ deriveOverImpl)
        (((callImplOver hash forgerHash (topFlagAnswerOver hash D
          (idealTopPart hash D pads (dealerTarget hash)) (dealerSearch hash) top) t).run f).run st).run).run q₁)
      ((simulateQ ((deriveIdealImpl Dset ∘ₛ deriveRestrictImpl enc p) ∘ₛ deriveOverImpl)
        (((callImplOver hash forgerHash (topFlagAnswerOver hash D
          (idealTopPart hash D pads (signatureTarget hash gen)) (dealerSearch hash) top) t).run f).run
            st).run).run q₂)
      (fun z₁ z₂ => z₁.1 = z₂.1 ∧ ReplayRel enc p Dset hash gen dealer z₁.1.1.2 z₁.2 z₂.2) := by
  obtain ⟨hs, hd, hgen, hinv⟩ := h
  subst hd
  simp only [QueryImpl.simulateQ_compose]
  rcases t with t | request | request
  · have e₁ : ∀ answer : Tsig.SignerState C → (request : TopRequest C) →
        OracleComp (DeriveOverSpec X) ((TopSessionSpec C request × Bool) × Tsig.SignerState C),
        (((callImplOver hash forgerHash answer (.inl t)).run f).run st).run =
          (fun a => (((a, (t :: f.1, f.2)), st), ∅)) <$> forgerHash t := fun _ => by
      simp [callImplOver, StateT.run_monadLift]
    rw [e₁, e₁]
    simp only [simulateQ_map, StateT.run_map]
    refine relTriple_map (relTriple_post_mono
      (relTriple_and_support (deriveIdeal_relTriple_logEquiv _ q₁ q₂ hs)) ?_)
    rintro z₁ z₂ ⟨⟨e, hl⟩, hz₁, -⟩
    exact ⟨by rw [e], hl, rfl, hgen.of_run hz₁, fun b t ht => (hinv b t ht).of_run hz₁⟩
  · have e₁ : ∀ answer : Tsig.SignerState C → (request : TopRequest C) →
        OracleComp (DeriveOverSpec X) ((TopSessionSpec C request × Bool) × Tsig.SignerState C),
        (((callImplOver hash forgerHash answer (.inr (.inl request))).run f).run st).run =
          (fun p => (((p.1.1, f), p.1.2), p.2)) <$> ((staticOperators hash request).run st).run :=
      fun _ => run_lift_layers (staticOperators hash request) f st
    rw [e₁, e₁]
    simp only [simulateQ_map, StateT.run_map]
    refine relTriple_map (relTriple_post_mono
      (relTriple_and_support (deriveIdeal_relTriple_logEquiv _ q₁ q₂ hs)) ?_)
    rintro z₁ z₂ ⟨⟨e, hl⟩, hz₁, -⟩
    obtain ⟨hd', hinv'⟩ := staticOperators_readOnly hash st (htree _ _ _) request q₁ hinv hz₁
    exact ⟨by rw [e], hl, hd', hgen.of_run hz₁, hinv'⟩
  · have e₁ : ∀ answer : Tsig.SignerState C → (request : TopRequest C) →
        OracleComp (DeriveOverSpec X) ((TopSessionSpec C request × Bool) × Tsig.SignerState C),
        (((callImplOver hash forgerHash answer (.inr (.inr request))).run f).run st).run =
          (fun r => (((r.1.1, (f.1, f.2 || r.1.2)), r.2), ∅)) <$> answer st request := fun _ => by
      simp [callImplOver]
    rw [e₁, e₁]
    simp only [simulateQ_map, StateT.run_map]
    refine relTriple_map (relTriple_post_mono (topFlagAnswerOver_relTriple hash hsearch htree D pads
      gen top q₁ q₂ hs st hgen hinv request) ?_)
    rintro z₁ z₂ ⟨e, hl, hd', hgen', hinv'⟩
    exact ⟨by rw [e], hl, hd', hgen', hinv'⟩

open OracleComp.ProgramLogic.Relational in
/-- **The coupling of the run of the forger with the two targets.** From two states with one byte
cache, one table and one set of logged inputs, under `ReplayRel` at the start, the corruption and
the run of the forger with the parts from `dealerTarget` and from `signatureTarget` have one output
and end in two such states. -/
private theorem forgerRun_relTriple (hash : Tsig.Hash C (OracleComp (DeriveOverSpec X)))
    (hsearch : ∀ st b tree ρ', IsQueryBoundP (simulateQ (deriveRestrictImpl enc p)
      (simulateQ deriveOverImpl (dealerSearch hash st b tree ρ'))) IsDeriveCoin 0)
    (htree : ∀ publicParam seeds top b, IsQueryBoundP (simulateQ (deriveRestrictImpl enc p)
      (simulateQ deriveOverImpl (Tsig.bottomTree hash publicParam seeds top b))) IsDeriveCoin 0)
    (D : Coalition C) (forgerHash : QueryImpl (unifSpec + HashSpec) (OracleComp (DeriveOverSpec X)))
    (pads : CellPadIndex C → Digest) (gen top : GenTree) (B : TopForger HashSpec C)
    (out : Tsig.PublicOutput) (st : Tsig.SignerState C) (q₁ q₂ : DeriveState {x // p x})
    (h : ReplayRel enc p Dset hash gen st.dealer st q₁ q₂) :
    RelTriple
      ((simulateQ ((deriveIdealImpl Dset ∘ₛ deriveRestrictImpl enc p) ∘ₛ deriveOverImpl)
        ((((do
          let coalition ← StateT.lift (corruptCoalition hash D)
          simulateQ (callImplOver hash forgerHash (topFlagAnswerOver hash D
            (idealTopPart hash D pads (dealerTarget hash)) (dealerSearch hash) top))
            (B.main ⟨out.publicKey, top, coalition⟩) :
              CallOverM (HashSpec + (X →ₒ HashOutput)) C Tsig.Forgery).run ([], false)).run st).run)).run q₁)
      ((simulateQ ((deriveIdealImpl Dset ∘ₛ deriveRestrictImpl enc p) ∘ₛ deriveOverImpl)
        ((((do
          let coalition ← StateT.lift (corruptCoalition hash D)
          simulateQ (callImplOver hash forgerHash (topFlagAnswerOver hash D
            (idealTopPart hash D pads (signatureTarget hash gen)) (dealerSearch hash) top))
            (B.main ⟨out.publicKey, top, coalition⟩) :
              CallOverM (HashSpec + (X →ₒ HashOutput)) C Tsig.Forgery).run ([], false)).run st).run)).run q₂)
      (fun z₁ z₂ => z₁.1 = z₂.1 ∧ LogEquiv z₁.2 z₂.2) := by
  obtain ⟨hs, -, hgen, hinv⟩ := h
  simp only [StateT.run_bind, WriterT.run_bind']
  refine relTriple_simulateQ_run_bind _ (relTriple_and_support
    (R := fun z₁ z₂ => z₁.1 = z₂.1 ∧ LogEquiv z₁.2 z₂.2) ?_) fun y₁ y₂ hy => ?_
  · simp only [QueryImpl.simulateQ_compose]
    exact deriveIdeal_relTriple_logEquiv _ q₁ q₂ hs
  obtain ⟨⟨e, hl⟩, hy₁, -⟩ := hy
  rw [← e]
  rw [run_lift_layers, simulateQ_map, StateT.run_map, support_map] at hy₁
  obtain ⟨y₀, hy₀, rfl⟩ := hy₁
  obtain ⟨hd, htr⟩ := corruptCoalition_trees hash D st (mem_support_of_mem_support_simulateQ_run _ _ _ hy₀)
  simp only [QueryImpl.simulateQ_compose] at hy₀
  simp only [simulateQ_map, StateT.run_map]
  refine relTriple_map (relTriple_post_mono (simulateQ_run_layers_rel₃ _ _ _
    (fun _ st' q₁ q₂ => ReplayRel enc p Dset hash gen st.dealer st' q₁ q₂)
    (fun t f st' q₁ q₂ h => callImplOver_relTriple hash hsearch htree D forgerHash pads gen top
      st.dealer t f st' q₁ q₂ h) _ _ _ _ _ ⟨hl, hd, hgen.of_run hy₀, fun b t ht => ?_⟩) ?_)
  · rw [htr] at ht
    exact (hinv b t ht).of_run hy₀
  · intro a b hab
    exact ⟨by rw [hab.1], hab.2.1⟩

open OracleComp.ProgramLogic.Relational in
/-- **The coupling of the flag runs with the two targets.** From two states with one byte cache,
one table and one set of logged inputs, with each stored bottom tree read-only at the first state,
the flag runs on the top tree of the dealer with the parts from `dealerTarget` and from
`signatureTarget` have one output and end in two such states. -/
private theorem flagCallRunOver_relTriple (hash : Tsig.Hash C (OracleComp (DeriveOverSpec X)))
    (hsearch : ∀ st b tree ρ', IsQueryBoundP (simulateQ (deriveRestrictImpl enc p)
      (simulateQ deriveOverImpl (dealerSearch hash st b tree ρ'))) IsDeriveCoin 0)
    (htree : ∀ publicParam seeds top b, IsQueryBoundP (simulateQ (deriveRestrictImpl enc p)
      (simulateQ deriveOverImpl (Tsig.bottomTree hash publicParam seeds top b))) IsDeriveCoin 0)
    (hdealer : ∀ publicParam seeds, IsQueryBoundP (simulateQ (deriveRestrictImpl enc p)
      (simulateQ deriveOverImpl (dealerTree hash publicParam seeds .top))) IsDeriveCoin 0)
    (D : Coalition C) (forgerHash : QueryImpl (unifSpec + HashSpec) (OracleComp (DeriveOverSpec X)))
    (B : TopForger HashSpec C) (out : Tsig.PublicOutput) (st : Tsig.SignerState C)
    (q₁ q₂ : DeriveState {x // p x}) (hs : LogEquiv q₁ q₂)
    (hinv : ∀ b t, st.trees b = some (some t) → ReadOnlyAt enc p Dset q₁
      (Tsig.bottomTree hash st.dealer.publicParam st.dealer.seeds st.dealer.top b) (some t)) :
    RelTriple
      ((simulateQ ((deriveIdealImpl Dset ∘ₛ deriveRestrictImpl enc p) ∘ₛ deriveOverImpl)
        (flagCallRunOver hash D forgerHash
          (fun dealer => do
            let top ← dealerTree hash dealer.publicParam dealer.seeds .top
            let pads ← samplePads
            pure (top, pads))
          (fun pads => topFlagAnswerOver hash D (idealTopPart hash D pads (dealerTarget hash))
            (dealerSearch hash)) B out st)).run q₁)
      ((simulateQ ((deriveIdealImpl Dset ∘ₛ deriveRestrictImpl enc p) ∘ₛ deriveOverImpl)
        (flagCallRunOver hash D forgerHash
          (fun dealer => do
            let top ← dealerTree hash dealer.publicParam dealer.seeds .top
            let pads ← samplePads
            pure (top, pads))
          (fun pads top => topFlagAnswerOver hash D (idealTopPart hash D pads (signatureTarget hash top))
            (dealerSearch hash) top) B out st)).run q₂)
      (fun z₁ z₂ => z₁.1 = z₂.1 ∧ LogEquiv z₁.2 z₂.2) := by
  unfold flagCallRunOver
  refine relTriple_simulateQ_run_bind _ (relTriple_and_support
    (R := fun z₁ z₂ => z₁.1 = z₂.1 ∧ LogEquiv z₁.2 z₂.2) ?_) fun y₁ y₂ hy => ?_
  · simp only [QueryImpl.simulateQ_compose]
    exact deriveIdeal_relTriple_logEquiv _ q₁ q₂ hs
  obtain ⟨⟨e, hl⟩, hy₁, -⟩ := hy
  rw [← e]
  simp only [QueryImpl.simulateQ_compose, simulateQ_bind, StateT.run_bind, mem_support_bind_iff,
    simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy₁
  obtain ⟨a, ha, b, hb, rfl⟩ := hy₁
  have hgen := (readOnlyAt_of_mem_support (hdealer _ _) ha).of_run hb
  dsimp only
  refine relTriple_simulateQ_run_bind _ (relTriple_and_support (forgerRun_relTriple hash hsearch htree
    D forgerHash b.1 a.1 a.1 B out st _ _ ⟨hl, rfl, hgen, fun b' t ht => ?_⟩)) fun x₁ x₂ hx => ?_
  · exact ((hinv b' t ht).of_run ha).of_run hb
  obtain ⟨⟨e', hl'⟩, -, -⟩ := hx
  rw [← e']
  simp only [QueryImpl.simulateQ_compose]
  exact deriveIdeal_relTriple_logEquiv _ _ _ hl'

open OracleComp.ProgramLogic.Relational in
/-- **The coupling of the flag bodies with the two targets.** The flag bodies on the top tree of
the dealer with the parts from `dealerTarget` and from `signatureTarget` have one output and end in
two states with one byte cache, one table and one set of logged inputs. -/
private theorem flagCallBodyOver_relTriple (hash : Tsig.Hash C (OracleComp (DeriveOverSpec X)))
    (hsearch : ∀ st b tree ρ', IsQueryBoundP (simulateQ (deriveRestrictImpl enc p)
      (simulateQ deriveOverImpl (dealerSearch hash st b tree ρ'))) IsDeriveCoin 0)
    (htree : ∀ publicParam seeds top b, IsQueryBoundP (simulateQ (deriveRestrictImpl enc p)
      (simulateQ deriveOverImpl (Tsig.bottomTree hash publicParam seeds top b))) IsDeriveCoin 0)
    (hdealer : ∀ publicParam seeds, IsQueryBoundP (simulateQ (deriveRestrictImpl enc p)
      (simulateQ deriveOverImpl (dealerTree hash publicParam seeds .top))) IsDeriveCoin 0)
    (D : Coalition C) (forgerHash : QueryImpl (unifSpec + HashSpec) (OracleComp (DeriveOverSpec X)))
    (B : TopForger HashSpec C) (publicParam : BitVec 128) (seeds : C.Term → Seed)
    (pairKeys : C.Pair → Seed) (q₁ q₂ : DeriveState {x // p x}) (hs : LogEquiv q₁ q₂) :
    RelTriple
      ((simulateQ ((deriveIdealImpl Dset ∘ₛ deriveRestrictImpl enc p) ∘ₛ deriveOverImpl)
        (flagCallBodyOver hash D forgerHash
          (fun dealer => do
            let top ← dealerTree hash dealer.publicParam dealer.seeds .top
            let pads ← samplePads
            pure (top, pads))
          (fun pads => topFlagAnswerOver hash D (idealTopPart hash D pads (dealerTarget hash))
            (dealerSearch hash)) B publicParam seeds pairKeys)).run q₁)
      ((simulateQ ((deriveIdealImpl Dset ∘ₛ deriveRestrictImpl enc p) ∘ₛ deriveOverImpl)
        (flagCallBodyOver hash D forgerHash
          (fun dealer => do
            let top ← dealerTree hash dealer.publicParam dealer.seeds .top
            let pads ← samplePads
            pure (top, pads))
          (fun pads top => topFlagAnswerOver hash D (idealTopPart hash D pads (signatureTarget hash top))
            (dealerSearch hash) top) B publicParam seeds pairKeys)).run q₂)
      (fun z₁ z₂ => z₁.1 = z₂.1 ∧ LogEquiv z₁.2 z₂.2) := by
  unfold flagCallBodyOver
  refine relTriple_simulateQ_run_bind _ (relTriple_and_support
    (R := fun z₁ z₂ => z₁.1 = z₂.1 ∧ LogEquiv z₁.2 z₂.2) ?_) fun y₁ y₂ hy => ?_
  · simp only [QueryImpl.simulateQ_compose]
    exact deriveIdeal_relTriple_logEquiv _ q₁ q₂ hs
  obtain ⟨⟨e, hl⟩, -, -⟩ := hy
  rw [← e]
  refine relTriple_simulateQ_run_bind _ (flagCallRunOver_relTriple hash hsearch htree hdealer D
    forgerHash B _ _ _ _ hl fun b t ht => by simp at ht) fun x₁ x₂ hx => ?_
  rw [← hx.1]
  simp only [simulateQ_pure, StateT.run_pure]
  exact relTriple_pure_pure ⟨rfl, hx.2⟩

end Ideal

section Coins

/-- A coin call of `DeriveOverSpec`. -/
def IsOverCoin {X : Type} : (DeriveOverSpec X).Domain → Prop
  | .inl _ => True
  | _ => False

variable {X : Type} (enc : X → HashInput) (p : X → Prop)

/-- A computation of `DeriveOverSpec X` with no coin call has no coin call in the world with hidden
calls on the cells of `p`. -/
theorem isQueryBoundP_restrict_over {α : Type} (oa : OracleComp (DeriveOverSpec X) α)
    (h : IsQueryBoundP oa IsOverCoin 0) :
    IsQueryBoundP (simulateQ (deriveRestrictImpl enc p) (simulateQ deriveOverImpl oa)) IsDeriveCoin 0 := by
  refine isQueryBoundP_simulateQ_of_step _ IsDeriveCoin IsDeriveCoin (fun t => ?_) _ 0
    (isQueryBoundP_simulateQ_of_step _ IsOverCoin IsDeriveCoin (fun t => ?_) _ 0 h)
  · rcases t with (n | b) | x
    · exact (isQueryBoundP_query_iff _ _ _).2 fun _ => by simp [IsDeriveCoin]
    · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim
    · by_cases hx : p x
      · simp only [deriveRestrictImpl, hx, dite_true]
        exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim
      · simp only [deriveRestrictImpl, hx, dite_false]
        exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim
  · rcases t with n | b | x
    · exact (isQueryBoundP_query_iff _ _ _).2 fun _ => by simp [IsOverCoin]
    · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim
    · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim

variable (D : Coalition C) (u : {n : KeyName C // Hidden D n} → Seed)

private theorem named_byte_noCoin (b : HashInput) :
    IsQueryBoundP (simulateQ deriveBackImpl (simulateQ (liftDerive (X := TopX C D))
      (liftM (liftM (HashSpec.query b) : OracleComp HashSpec _) : OracleComp (unifSpec + HashSpec) _)))
      IsOverCoin 0 := by
  rw [named_byte_eq]
  exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim

/-- A named lane hash uses no coins. -/
theorem namedOver_lanes_noCoin (x : Array UInt64) :
    IsQueryBoundP ((namedOver D u).lanes x) IsOverCoin 0 := by
  simp only [namedOver, namedTsig, Mpc.mapHash, Reduction.MapMonad.mapHash, Tsig.romHash,
    Tsig.Hash.ofBytes, EthLib.Cryptography.HashSig.queryLanes, EthLib.Cryptography.HashSig.oracleHash,
    simulateQ_map]
  exact named_byte_noCoin D _

/-- A named PRF call uses no coins. -/
theorem namedOver_prf_noCoin (seed : Seed) (x : Tsig.Point) :
    IsQueryBoundP ((namedOver D u).prf seed x) IsOverCoin 0 := by
  change IsQueryBoundP (simulateQ deriveBackImpl ((namedTsig D u).prf seed x)) _ 0
  cases h : topPlaceName D u seed with
  | none =>
    have e : (namedTsig D u).prf seed x =
        simulateQ (liftDerive (X := TopX C D)) ((Tsig.romHash C).prf seed x) := by
      simp only [namedTsig, h]
      rfl
    rw [e]
    simp only [Tsig.romHash, Tsig.Hash.ofBytes, simulateQ_map, isQueryBoundP_map_iff]
    exact named_byte_noCoin D _
  | some n =>
    simp only [namedTsig, h, hiddenBytes, simulateQ_map, isQueryBoundP_map_iff]
    exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim

/-- A named mask call uses no coins. -/
theorem namedOver_mask_noCoin (key : Seed) (x : Tsig.Point) (message : Message) (J : C.Quorum) :
    IsQueryBoundP ((namedOver D u).mask key x message J) IsOverCoin 0 := by
  change IsQueryBoundP (simulateQ deriveBackImpl ((namedTsig D u).mask key x message J)) _ 0
  cases h : topPlaceName D u key with
  | none =>
    have e : (namedTsig D u).mask key x message J =
        simulateQ (liftDerive (X := TopX C D)) ((Tsig.romHash C).mask key x message J) := by
      simp only [namedTsig, h]
      rfl
    rw [e]
    simp only [Tsig.romHash, Tsig.Hash.ofBytes, simulateQ_map, isQueryBoundP_map_iff]
    exact named_byte_noCoin D _
  | some n =>
    simp only [namedTsig, h, hiddenBytes, simulateQ_map, isQueryBoundP_map_iff]
    exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim

/-- `namedOver` in the monad of the computations with no coin call. -/
def namedOverNoCoin : Tsig.Hash C (NoCallComp (DeriveOverSpec (TopX C D)) IsOverCoin) where
  lanes x := ⟨_, namedOver_lanes_noCoin D u x⟩
  prf seed x := ⟨_, namedOver_prf_noCoin D u seed x⟩
  mask key x message J := ⟨_, namedOver_mask_noCoin D u key x message J⟩

private theorem namedOver_dealerTree_noCoin (publicParam : PublicParam) (seeds : C.Term → Seed) (tree : Tree) :
    IsQueryBoundP (dealerTree (namedOver D u) publicParam seeds tree) IsOverCoin 0 := by
  have e : dealerTree (namedOver D u) publicParam seeds tree =
      (dealerTree (namedOverNoCoin D u) publicParam seeds tree).val :=
    (dealerTree_map (fun {β} (x : NoCallComp (DeriveOverSpec (TopX C D)) IsOverCoin β) => x.val)
      (fun _ => rfl) (fun _ _ => rfl) (namedOverNoCoin D u)
      publicParam seeds tree).symm
  rw [e]
  exact (dealerTree (namedOverNoCoin D u) publicParam seeds tree).noCall

/-- Building a bottom tree with named hash calls uses no coins. -/
theorem namedOver_bottomTree_noCoin (publicParam : PublicParam) (seeds : C.Term → Seed)
    (top : Tsig.TopTree) (b : Fin (2 ^ LAYER_HEIGHT)) :
    IsQueryBoundP (Tsig.bottomTree (namedOver D u) publicParam seeds top b) IsOverCoin 0 := by
  have e : Tsig.bottomTree (namedOver D u) publicParam seeds top b =
      (Tsig.bottomTree (namedOverNoCoin D u) publicParam seeds top b).val :=
    (bottomTree_map_monad (fun {β} (x : NoCallComp (DeriveOverSpec (TopX C D)) IsOverCoin β) => x.val)
      (fun _ => rfl) (fun _ _ => rfl) (namedOverNoCoin D u)
      publicParam seeds top b).symm
  rw [e]
  exact (Tsig.bottomTree (namedOverNoCoin D u) publicParam seeds top b).noCall

private theorem namedOver_dealerSearch_noCoin (st : Tsig.SignerState C) (b : Fin (2 ^ LAYER_HEIGHT))
    (tree : Tsig.BottomTree) (ρ' : Digest) :
    IsQueryBoundP (dealerSearch (namedOver D u) st b tree ρ') IsOverCoin 0 := by
  have hF : ∀ x, IsQueryBoundP (Tsig.F (namedOver D u) st.dealer.seeds x) IsOverCoin 0 := fun x => by
    have e : Tsig.F (namedOver D u) st.dealer.seeds x =
        (Tsig.F (namedOverNoCoin D u) st.dealer.seeds x).val :=
      (F_map_monad (fun {β} (x : NoCallComp (DeriveOverSpec (TopX C D)) IsOverCoin β) => x.val)
      (fun _ => rfl) (fun _ _ => rfl) (namedOverNoCoin D u) _ x).symm
    rw [e]
    exact (Tsig.F (namedOverNoCoin D u) st.dealer.seeds x).noCall
  unfold dealerSearch
  refine isQueryBoundP_bind_zero _ _ (hF _) fun ρ => ?_
  split
  · refine isQueryBoundP_bind_zero _ _ ?_ fun _ => isQueryBoundP_pure _ _ _
    have e : messageDigest (namedOver D u).lanes st.dealer.publicParam .top (topKey b)
        tree.root.toArray tree.topSignature.randomizer =
        (messageDigest (namedOverNoCoin D u).lanes st.dealer.publicParam .top (topKey b)
          tree.root.toArray tree.topSignature.randomizer).val :=
      (th_map_monad (fun {β} (x : NoCallComp (DeriveOverSpec (TopX C D)) IsOverCoin β) => x.val)
      (fun _ => rfl) (fun _ _ => rfl) (namedOverNoCoin D u).lanes st.dealer.publicParam _ _).symm
    rw [e]
    exact (messageDigest (namedOverNoCoin D u).lanes st.dealer.publicParam .top (topKey b)
      tree.root.toArray tree.topSignature.randomizer).noCall
  · exact isQueryBoundP_pure _ _ _

end Coins

section Body

variable {ι : Type} {hs : OracleSpec ι} (hash : Tsig.Hash C (OracleComp (unifSpec + hs)))
  (D : Coalition C) (forgerHash : QueryImpl (unifSpec + HashSpec) (OracleComp (unifSpec + hs)))
  (B : TopForger HashSpec C)

/-- The body with the top tree of the dealer of `searchCallBodyOver` and the operators of
`rowsCallBodyOver`, with the targets from the top tree. -/
def searchRowsCallBodyOver :=
  flagCallBodyOver hash D forgerHash
    (fun dealer => do
      let top ← dealerTree hash dealer.publicParam dealer.seeds .top
      let pads ← samplePads
      pure (top, pads))
    (fun pads top => topFlagAnswerOver hash D (idealTopPart hash D pads (signatureTarget hash top))
      (dealerSearch hash) top) B

end Body

variable (D : Coalition C) (Th : HashInput → HashOutput)

/-- **Target replay** preserves the probability of a flag or a logged hidden input when the
dealer target is replaced by the signature target on matched cells. -/
private def TopRowsReplayLaw : Prop :=
  C.n ≤ 32 → ∀ (B : TopForger HashSpec C) (publicParam : BitVec 128) (w v : SeedPriv C)
    (u : {n : KeyName C // Hidden D n} → Seed), TopPlaceholders D w u → TopGood D w v →
    Pr{let z ← (simulateQ (deriveIdealImpl (topDset D w))
        (simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl
          (searchCallBodyOver (namedOver D u) D forgerOver B publicParam
            (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair)))).run
        ⟨baseCache Th, ∅, []⟩}[anyFlag (callFlags D ⟨Tsig.lanes2 publicParam,
          (mergePriv D w v).term, (mergePriv D w v).pair, z.1.1⟩ z.1.2) = true ∨
        DeriveBad (fun x : {x // TopMatched D x} => topEnc D v x.1) z.2] =
      Pr{let z ← (simulateQ (deriveIdealImpl (topDset D w))
          (simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl
            (searchRowsCallBodyOver (namedOver D u) D forgerOver B publicParam
              (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair)))).run
          ⟨baseCache Th, ∅, []⟩}[anyFlag (callFlags D ⟨Tsig.lanes2 publicParam,
            (mergePriv D w v).term, (mergePriv D w v).pair, z.1.1⟩ z.1.2) = true ∨
          DeriveBad (fun x : {x // TopMatched D x} => topEnc D v x.1) z.2]

/-- **Row exchange** preserves the probability of a flag or a logged hidden input when uniform
rows replace the dealer's masked rows on matched cells. -/
def TopRowsSwapLaw : Prop :=
  C.n ≤ 32 → ∀ (B : TopForger HashSpec C) (publicParam : BitVec 128) (w v : SeedPriv C)
    (u : {n : KeyName C // Hidden D n} → Seed), TopPlaceholders D w u → TopGood D w v →
    Pr{let z ← (simulateQ (deriveIdealImpl (topDset D w))
        (simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl
          (searchRowsCallBodyOver (namedOver D u) D forgerOver B publicParam
            (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair)))).run
        ⟨baseCache Th, ∅, []⟩}[anyFlag (callFlags D ⟨Tsig.lanes2 publicParam,
          (mergePriv D w v).term, (mergePriv D w v).pair, z.1.1⟩ z.1.2) = true ∨
        DeriveBad (fun x : {x // TopMatched D x} => topEnc D v x.1) z.2] =
      Pr{let z ← (simulateQ (deriveIdealImpl (topDset D w))
          (simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl
            (rowsCallBodyOver (namedOver D u) D forgerOver B false publicParam
              (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair)))).run
          ⟨baseCache Th, ∅, []⟩}[anyFlag (callFlags D ⟨Tsig.lanes2 publicParam,
            (mergePriv D w v).term, (mergePriv D w v).pair, z.1.1⟩ z.1.2) = true ∨
          DeriveBad (fun x : {x // TopMatched D x} => topEnc D v x.1) z.2]

/-- Target replay and row exchange together preserve the event probability in the ideal world.
-/
private theorem topRowsIdealLaw_of_replay_swap (replay : TopRowsReplayLaw D Th)
    (swap : TopRowsSwapLaw D Th) : TopRowsIdealLaw D Th :=
  fun hn B publicParam w v u hu hg =>
    (replay hn B publicParam w v u hu hg).trans (swap hn B publicParam w v u hu hg)

open OracleComp.ProgramLogic.Relational in
/-- The cached trees and the dealer search are read-only, so both targets give equal outputs and
sets of logged inputs. -/
private theorem topRowsReplayLaw : TopRowsReplayLaw D Th := by
  intro _ B publicParam w v u _ _
  have e : ∀ {α : Type} (oa : OracleComp (DeriveOverSpec (TopX C D)) α),
      simulateQ (deriveIdealImpl (topDset D w)) (simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D))
        (simulateQ deriveOverImpl oa)) =
      simulateQ ((deriveIdealImpl (topDset D w) ∘ₛ deriveRestrictImpl (topEnc D v) (TopMatched D)) ∘ₛ
        deriveOverImpl) oa := fun oa => by
    simp only [QueryImpl.simulateQ_compose]
  rw [e, e]
  unfold searchCallBodyOver searchRowsCallBodyOver
  have hs : LogEquiv (⟨baseCache Th, ∅, []⟩ : DeriveState {x // TopMatched D x}) ⟨baseCache Th, ∅, []⟩ := by
    unfold LogEquiv
    exact ⟨rfl, rfl, fun _ => Iff.rfl⟩
  have key := flagCallBodyOver_relTriple (Dset := topDset D w) (namedOver D u)
    (fun st b tree ρ' => isQueryBoundP_restrict_over (topEnc D v) (TopMatched D) _
      (namedOver_dealerSearch_noCoin D u st b tree ρ'))
    (fun publicParam seeds top b => isQueryBoundP_restrict_over (topEnc D v) (TopMatched D) _
      (namedOver_bottomTree_noCoin D u publicParam seeds top b))
    (fun publicParam seeds => isQueryBoundP_restrict_over (topEnc D v) (TopMatched D) _
      (namedOver_dealerTree_noCoin D u publicParam seeds .top))
    D forgerOver B publicParam (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair
    _ _ hs
  have himp : ∀ {s₁ s₂ : DeriveState {x // TopMatched D x}}, LogEquiv s₁ s₂ →
      DeriveBad (fun x : {x // TopMatched D x} => topEnc D v x.1) s₁ →
        DeriveBad (fun x : {x // TopMatched D x} => topEnc D v x.1) s₂ := by
    intro s₁ s₂ h hb
    obtain ⟨-, -, hl⟩ := h
    obtain ⟨t, ht, x, hx⟩ := hb
    exact ⟨t, (hl t).1 ht, x, hx⟩
  refine le_antisymm (prEvent_le_of_relTriple key fun a b h ha => ?_)
    (prEvent_le_of_relTriple (relTriple_symm key) fun b a h hb => ?_)
  · rw [← h.1]
    exact ha.imp id (himp h.2)
  · rw [h.1]
    obtain ⟨c, t, hl⟩ := h.2
    exact hb.imp id (himp (by unfold LogEquiv; exact ⟨c.symm, t.symm, fun e => (hl e).symm⟩))

/-- Row exchange suffices for the ideal row law once the targets agree. -/
private theorem topRowsIdealLaw_of_swap (swap : TopRowsSwapLaw D Th) : TopRowsIdealLaw D Th :=
  topRowsIdealLaw_of_replay_swap D Th (topRowsReplayLaw D Th) swap

/-- The parts law, row exchange and joint event law imply top session emulation within the
quorum encoding limit. -/
theorem topSessionEmulation_of_parts_swap (hn : C.n ≤ 32)
    (parts : ∀ D : Coalition C, TopPartsIdealLaw D Th) (swap : ∀ D : Coalition C, TopRowsSwapLaw D Th)
    (joint : TopJointIdentity (C := C) Th) : topSessionEmulation (C := C) Th :=
  topSessionEmulation_of_idealLaws Th hn parts (fun D => topRowsIdealLaw_of_swap D Th (swap D)) joint

end ThresholdLeanXmss.Dkg.TreeGeneration
