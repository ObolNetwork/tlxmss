module

public import ThresholdLeanXmssDkg.Constants

/-!
# The DKG: circuits and jobs

The layered Boolean circuits that the MPC evaluates, the jobs on the threshold PRF values, and the
rounds of a run.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

/-- The sum of some wires and a public constant. -/
structure Affine where
  wires : List ℕ
  const : Bit

/-- A layered Boolean circuit.
Each layer appends the products of its pairs to the wires. -/
structure Circuit where
  layers : List (List (Affine × Affine))
  outputs : List Affine

def Affine.eval (a : Affine) (w : List Bit) : Bit := (a.wires.map fun k => w.getD k 0).sum + a.const

def Circuit.eval (c : Circuit) (x : List Bit) : List Bit :=
  let w := c.layers.foldl (fun w layer => w ++ layer.map fun ab => ab.1.eval w * ab.2.eval w) x
  c.outputs.map (·.eval w)

/-- What a job computes from the threshold PRF values of its points. -/
inductive JobKind
  /-- `y_3` from `F(x_0)` on chain `l` of top key `e`. -/
  | chainEnd (e : UInt32) (l : Fin V)
  /-- `y_1 + F(x_1)`, `y_2 + F(x_2)` and `y_3` from `F(x_0), F(x_1), F(x_2)` on bottom key `e`. -/
  | chainRow (e : UInt32) (l : Fin V)
  /-- `y_p` from `F(x_0)` on chain `l` of top key `e`. -/
  | chainValue (e : UInt32) (l : Fin V) (p : Fin CHAIN_LENGTH)
  /-- `c_e` from `F(A_rnd(e))` on bottom key `e`. -/
  | commitment (e : UInt32)
  /-- `F(A_rnd(e))` itself. -/
  | randomizer

/-- A job on the threshold PRF values `F(x)` of some points `x`. -/
structure Job where
  kind : JobKind
  points : List Tsig.Point

/-- The Boolean circuit of each job kind under each public parameter, which the MPC evaluates. -/
abbrev Circuits := PublicParam → JobKind → Circuit

/-- The most AND layers of the circuits of a run. -/
def depth (jobs : List Circuit) : ℕ := (jobs.map (·.layers.length)).foldl max 0

/-- The tuple bits that the check of a run covers, namely the AND gates and the outputs. -/
def tupleCount (jobs : List Circuit) : ℕ :=
  ((List.range (depth jobs)).map fun layer =>
      (jobs.map fun job => (job.layers.getD layer []).length).sum).sum +
    (jobs.map (·.outputs.length)).sum

/-- The rounds of a run of `jobs`. -/
def runRounds (mode : ReshareMode) (jobs : List Circuit) : ℕ :=
  depth jobs * mode.rounds + 1 + 1 + 2 * halvings (tupleCount jobs) + 4 + 1

/-- The 128 bits of a digest, least significant first. -/
def bitsOfDigest (d : Digest) : List Bit :=
  List.ofFn fun k : Fin 128 =>
    if (if k.val < 64 then d.lo.toBitVec.getLsbD k.val else d.hi.toBitVec.getLsbD (k.val - 64))
    then 1 else 0

end ThresholdLeanXmss.Dkg
