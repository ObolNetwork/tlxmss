import ThresholdLeanXmss.Proofs.Bytes.Bytes
import ThresholdLeanXmss.Proofs.Bytes.Refinement

/-!
# Byte test vectors from the Rust code

Each check compares a Lean function with the bytes that the Rust code of `src/` gives.
The inputs are the committee `t = 2`, `n = 3`, the quorum `{0, 2}` and the bottom key `e = 0x10005`.

The literals are Rust outputs for this committee, quorum and bottom key. Some checks test bytes
only, and the others evaluate Keccak-256.
-/

set_option autoImplicit false

namespace ThresholdLeanXmss.Tsig.Vectors

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.Hash.Keccak (Lanes2 Lanes4 lanesBytes keccak256 keccak256Lanes)

/-- The vectors of the Rust code, as hexadecimal strings. -/
def rust : List (String × String) := [
  ("terms", "010204"),
  ("tag_prf", "74686c786d73732d7072665f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f"),
  ("tag_mask", "74686c786d73732d6d61736b5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f"),
  ("public_parameter", "a0a1a2a3a4a5a6a7a8a9aaabacadaeaf"),
  ("message", "404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f"),
  ("e", "05000100"),
  ("seed_0", "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f"),
  ("seed_1", "202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f"),
  ("seed_2", "404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f"),
  ("k_02", "c0c1c2c3c4c5c6c7c8c9cacbcccdcecfd0d1d2d3d4d5d6d7d8d9dadbdcdddedf"),
  ("k_20", "c0c1c2c3c4c5c6c7c8c9cacbcccdcecfd0d1d2d3d4d5d6d7d8d9dadbdcdddedf"),
  ("x_chain_bottom_e_13_2", "050001000d0000400000000000000000"),
  ("x_chain_top_7_57_0", "07000000390080000000000000000000"),
  ("x_rnd_bottom_e", "05000100000000070000000000000000"),
  ("prf_input_seed0_x_chain", "74686c786d73732d7072665f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f050001000d0000400000000000000000"),
  ("prf_term_0_x_chain", "84c78c36769a92bbe81be80b38fe5b48"),
  ("prf_term_1_x_chain", "1249c7ee3f0413c89a341afd60c0e52e"),
  ("prf_term_2_x_chain", "0eac7d19dc8d0d1e1b418faba7cb3d2c"),
  ("f_x_chain", "982236c195138c6d696e7d5dfff5834a"),
  ("f_x_top", "d3628591cc1932988282da06d3d4f7cb"),
  ("quorum_bits_0_2", "05000000"),
  ("mask_input_k02_x_chain", "74686c786d73732d6d61736b5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5fc0c1c2c3c4c5c6c7c8c9cacbcccdcecfd0d1d2d3d4d5d6d7d8d9dadbdcdddedf050001000d0000400000000000000000404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f05000000"),
  ("mask_k02_x_chain", "d92edc4bf7f6c2b08d9e990bf596949c"),
  ("eval_0_x_chain", "c5cb66bc147fdc660ceb0c5d329d4c9e"),
  ("eval_2_x_chain", "5de9507d816c500b65857100cd68cfd4"),
  ("f_x_rnd", "4bf5009ae01c689041115893391ff4f7"),
  ("commitment_input", "a0a1a2a3a4a5a6a7a8a9aaabacadaeaf050001000000002700000000000000004bf5009ae01c689041115893391ff4f700000000000000000000000000000000"),
  ("commitment", "b0fd8d4c255e5caf6a5112ef75a17776"),
  ("base_input", "a0a1a2a3a4a5a6a7a8a9aaabacadaeaf050001000000000700000000000000004bf5009ae01c689041115893391ff4f7404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f"),
  ("base_full", "d1851cb42d95fd14e3a7133596ed251a583e5edc4c15b9d809df2eef0220290d"),
  ("leaf_e", "7b8043e2591172d36528196f8b3dc12c"),
  ("f_x_rnd_top_1", "0f60519ef06031543e07b709792d5fc7"),
  ("f_x_e_13_0", "7e80b5322437ece5c62cb1aace79eba2"),
  ("f_x_e_13_1", "252d0ff94e4317dad944678c7e5fde94"),
  ("f_x_e_13_2", "982236c195138c6d696e7d5dfff5834a"),
  ("cpk_row_13", "e6c8fa5102b28012307efd0ed48f5d811d1cc3ff749593d98c2815e8f388a19f0efa23ed5528110db02b6691430a576f"),
  ("cpk_ends", "96a7000bab4eda802fa5fa7d095fdc1c7c9632b1e9f8997b5faa49091deb55fe63e3b860c40f9a30e26f025ef6902ece4d6f00ac95db4ccc93a191419cdaecd719d557857e87ee302711f2e9b40421b2f9f8653ea780b0fad12def2d45dcb2854e18aa44bdaae659690fea2a4af27c77715461a309cfd986395183d0c976652568b1421b328a5ea3d2a8e91dfe06eae878062c2e3eef84056eb0e33d805f4a647783228f7a5d0363fa6fdc73296f026df4228ccf745f417602b09d4b455276894660c5d49aa6fba3588240272f9ea6070efa23ed5528110db02b6691430a576fc05dfb57e34f8e1a8b79b678c107781567d51864bea7e2b1d37deaa32432460f14653f3b5f7aef8fc2bb79cc221e6211a480e2c15a01532ec08347971c9d044ecfa47fee8a11ec7d90b6551918811744cfa1f4dacbbdb95e6835a85b6f71efa1b1b18bad79a86a14dfafae125ae03808ccfe6e886c1a893ed673c0ad84233d6e6a61aa13f9d2fec98c223b8e00ea53b74db086c829f294e2764cd6118abd555bc26b861e4d8c187a60367d53d7bdf957d8a27a1bfeb90846e746869a90f6eccb2488388eecf99bbd6526b88cc6cbed2756776b27591dc7ddf3f325072668075aa633b942e9568d0c3d35e3f48bb00817c06a46424bf6f694de67ccf0c9346c69300f1fee3b6945b453caf9a23e7edb7c44f4c3c92b8c78d8173a19634e91b8559d1c3c9c1eb797e2e49553ea1a98bd0b508b8cdd3e190274d21e020af28ccefb46265d2d65a99d3591fd5c80185fd72f37ea7472635cb6b0a10d2e1522263f75190fdda49f21e225055f18847df7873e8bd4200885507c42e91d11d135ee236108bbde73f4d73a1ac7d4d30247bdda14d5fbea0df81b7ec52613dcdacbe77008c38c2d3bf8bfd649aeb229e75a1c051a27baa9d3171b34ebf544b7ddb7f4933f2d0eac79b180e0daa116fa8bd971240dc89358ceb372a1f2fb3d633aaea8a940c4f36be64aa307150d148ea5236c184a35787d36a6dde6480bd260773211bf29967abcd8732f9aa3501516008e854cd11330db1deba6ddd0157008f8bbfaa74405696e1185f2b728413a7a75ab25c5d320285f2e8a99ffc97f8b8f3ec06d67e0e6f4b6729910a845772d2b2f1e46b394f6fd1e96e1cddd2b4d4a16c1ec7299a242f86e90e1c9e092635aa3e76a873f9f09e9e43958209563675a213c966b557e8b60b489ac52b2eeabc11f7d4669d5594a3f5f3e85e421bf81c7cf87bd61eba28bc0d807cf5d54424c0297a62ce7c84384e4ce4d27b2eb0b7b7d45ad39cfb1e3"),
  ("signature", "6fb71cb42d95fd14e3a7133596ed251adbe99b55262e5732ab2be150e18003f87c9632b1e9f8997b5faa49091deb55fe63e3b860c40f9a30e26f025ef6902ece4600c9e6b78fee1ba1b068da88244cd1ecd6a324e6098254e3c8d99662604fd4f9f8653ea780b0fad12def2d45dcb2854e18aa44bdaae659690fea2a4af27c771d10d3005d1c608703ecc8f82af65696199acd244378db2025df84516c575d393f8645fd60c0d373c56588f1740ec9d37783228f7a5d0363fa6fdc73296f026d795e08b05ccbbf4a56968a29675a63d819a6b736d60842b9a1fe1ae5f5dc105f853ef53ee1861fb4e54668b50c7d22d535ca714c357d9fa4b4c2e4b979b6a91267d51864bea7e2b1d37deaa32432460f14653f3b5f7aef8fc2bb79cc221e621114a60d7ab7cd9f72fe0dea3caddb45ee1c10ef02d4d0affd4ceb226a4989943a9b8e3cb5047a5ff3e0d88da4ebebf4875bbdcadf1844f8c8220e3d73a49bb34493709ebaa6cbb153cc78609d0a87ace8b6d1e68b46fce4d73b2ee94906466add261c0109c2cec58fef1dc475cf2313fac26b861e4d8c187a60367d53d7bdf957d5a99022b6c78f9e9bfeac58165ea18c2488388eecf99bbd6526b88cc6cbed2756776b27591dc7ddf3f325072668075ab1148ea461b472d4a800692ca6a6664ec06a46424bf6f694de67ccf0c9346c69300f1fee3b6945b453caf9a23e7edb7c220b7093e33084a0b52a3f42e72c686b1c83d5e56fb67d50cbf32529c9465a684a1b7c837fa960cd230da52d45de09ff28e4ff454b3fba9cca9d16c9f0a12f4e05fcb21415fe507e8f246e49481036082fb721fec7da1691dcae63cdc901fbff427f570fac2d6cc55df8590f4e0d257808bbde73f4d73a1ac7d4d30247bdda14b4899cfe0229b4019335061a120c9ae3c38c2d3bf8bfd649aeb229e75a1c051a27baa9d3171b34ebf544b7ddb7f4933f2d0eac79b180e0daa116fa8bd971240d044483f9bf13f69b5d201b7911260ab411f1c5369269a12b710ae6e8c134799435787d36a6dde6480bd260773211bf29d592cd5269df4201c1ad1297745f5ebc891d4f8ea5bcdcc797060af4055b0b3e05696e1185f2b728413a7a75ab25c5d320285f2e8a99ffc97f8b8f3ec06d67e0e6f4b6729910a845772d2b2f1e46b394f6fd1e96e1cddd2b4d4a16c1ec7299a264689608aee0a87bba362842203803e1504315d4e52763ee970d8395bcf0607786e953b798b7abd1552ea8bdd15cda0553a012017b76bdfe66ba8b679fcbf12e8bc0d807cf5d54424c0297a62ce7c8439c5da1e6e7cd1442a8fe282992438db7"),
  ("trial", "9e31000000000000"),
  ("message_digest", "3d7e35c94794f37e9aba3f9eff540700"),
  ("codeword", "01030300020303010101030001020003030100010001010203000303020303010202010202020302030303000203010203030303000101010301"),
  ("node_children", "05b5d216d387960bbd11f99171f3ab4409f4cfb3257f8d4642d20040f00adc9b"),
  ("node_1_8000", "6540315df91f7852c5851d0ced99c2e7"),
  ("leaf_top_1", "e2a95e7ac822617d2d87b6c3539d8e57"),
  ("top_signature", "ad159d82bd0e2a198906ed7c6812504cd5b1a9d439f52243cbbd813538ef002631db8bdf26a84f366695b7bbeae597edd4fb0a7646bd9b53fa2dcffaa0df0487b4e6f4c57ce75c43c48519fde3953ffd4f9df9013ecaaea01abdc7f251780e54465101ed4e6c77c71f915408394eebbdc9eddc8b6856854c4a3151c42d34f2362786cb5370a4a9a89a062eb24e388b51a06b111e5478fd562a433c014b6c5cb447d5922532e541ca741ce9c9b74765fbc59419646b6f5f9c6b0a6d103480230fded3dcfa235428c2c49b906398460809d5541786889b1a47c120d49529a813471fb58f01d735c525ba6c3fd2a71017966e1ff09bc3148b8804b5ac0eac929e3ed94595301027508743285a498fb08ae56265b9941a2bec7c8540af3279795c0a9ae0a50726104167e215820b559301d7146ae345750513af313b7da75c8e286c1960c86a8395c7aed5d951779d593143670ecfab7ddb7821c54374213c233557754ab050fe3507e4de286bc97ca5dea2f65ce35fe4ce3468cfb448b085cbe89b57d85407b94145b2f0e934d45c8a223a2ff7d7f7ccbd5ebd2ec9aef716031d273b614c46a3e0b7c0a061a75876ed421a1024b9c92c57503b3f8cfc3c4516ec1f14a3b1297b3887524f5fac67dc7506a96b22079dc409dfc2d8734e857dffaa91109fd37c38e2b80f6ed096c62336ad2935d9ac542ac3cbcdb81e97fe760dd0ac85fe5e21f2904ac35176d90a608e2b5daeb5e5d8891483b58ad0afb9dfc1c3ed187879ce8a09c416304c9c819e27a13abfd548b11888bf72585ac6f10065debaba3ef971b934039f4c09b0d82cbfa9f07eee6a799f7d7e3e429f961cca17c664081ca53651f15b09998379cb2386a8707d14d92fcb8a73aaea007a37e099d6507df25641e48bacf6ed3d6baaeaf4717a67cf1ebe54171e4aef58b955fb7afc12662b1ecfe6a6c87cdb8c3f33857b5ec84515ed9e2833fe8a650d4f779360fd345264f4a6fcb781f6bb31e513bed5696b2b6b914b2f7899b956812d7259f85b9d479ea4078074db0cf3b4181439533f9ef734cdd349767ef8325a0dda0c7c7104a4a966a2c3735d3f8c6de409506840f8f8fd3500e8de0c288ea6e51cc5276cdd602e90e1c7708f56df4dbc5b248ff2381f27c51d685e32f6bd7f7619e96545b06f31105aacd4eab525cc4112d0ae32c66b8d3929ca4d7a2c0ab30fdbe4d1b0a460e7704c6b578167b9755094414262662b10e8293bac3e02e7ee57079f2be89764d93a5d4577fadde97d9f238e568350f982147c8bf5c5b0afe372a0343fc8f5986352ca5e6407ddfafe66ec20b1cf2a"),
  ("top_base_full", "d4d59682bd0e2a198906ed7c6812504c8de43783963e5702e853ff9661b715cd"),
  ("top_trial", "d93f060000000000")
]

/-- The bytes of a string of lowercase hexadecimal digits. -/
def hexBytes (s : String) : List UInt8 :=
  let digit (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87
  let rec go : List Char → List UInt8
    | a :: b :: rest => UInt8.ofNat (16 * digit a + digit b) :: go rest
    | _ => []
  go s.toList

/-- The bytes of a vector of the Rust code. -/
def vec (name : String) : List UInt8 := hexBytes ((rust.lookup name).getD "")

def digestAt (name : String) (offset : Nat := 0) : Digest := Lanes2.read ⟨(vec name).toArray⟩ offset

def seedAt (name : String) : Seed := Lanes4.read ⟨(vec name).toArray⟩ 0

def C2 : Committee := ⟨2, by decide⟩

def p0 : C2.Party := ⟨0, by decide⟩
def p1 : C2.Party := ⟨1, by decide⟩
def p2 : C2.Party := ⟨2, by decide⟩

/-- Term `k` of the Rust code is the set `{k}`, the bit set `1 << k`. -/
def term (k : C2.Party) : C2.Term := ⟨{k}, Finset.card_singleton k⟩

/-- The terms in the order of the Rust code. -/
def rustTerms : List C2.Term := [term p0, term p1, term p2]

def J02 : C2.Quorum := ⟨{p0, p2}, by decide⟩

def seeds (T : C2.Term) : Seed :=
  if p0 ∈ T.1 then seedAt "seed_0" else if p1 ∈ T.1 then seedAt "seed_1" else seedAt "seed_2"

def publicParam : PublicParam := digestAt "public_parameter"
def message : Message := Lanes4.read ⟨(vec "message").toArray⟩ 0
def e : UInt32 := 0x10005

/-- The hash of the signing with Keccak-256. -/
def hashId : Hash C2 Id := Hash.ofBytes (fun lanes => pure (keccak256Lanes lanes)) (fun bytes => pure (keccak256 bytes))

def xChain : Point := .chain .bottom e ⟨13, by decide⟩ ⟨2, by decide⟩
def xTop : Point := .chain .top 7 ⟨57, by decide⟩ ⟨0, by decide⟩
def xRnd : Point := .randomizer .bottom e

/-- The keys of operator `i` of the Rust code. Only `k_02` is in a vector. -/
def keys (i : C2.Party) : Keys C2 :=
  ⟨publicParam, fun T => if i ∈ C2.holders T then seeds T else ⟨0, 0, 0, 0⟩,
    fun j => if (i = p0 ∧ j = p2) ∨ (i = p2 ∧ j = p0) then seedAt "k_02" else ⟨0, 0, 0, 0⟩⟩

/-- `eval` over the terms in the order of the Rust code. `Committee.terms` has no computable
order. -/
def evalRust (keys : Keys C2) (i : C2.Party) (J : C2.Quorum) (x : Point) (message : Message) : Digest :=
  Id.run do
    let terms ← (rustTerms.filter (· ∈ L J i)).mapM fun T => hashId.prf (keys.seed T) x
    let masks ← (C2.parties.filter fun j => j ∈ J.1 ∧ j ≠ i).mapM fun j =>
      hashId.mask (keys.pairKey j) x message J
    return (terms ++ masks).foldl xor ⟨0, 0⟩

def fRust (x : Point) : Digest := (rustTerms.map fun T => (hashId.prf (seeds T) x).run).foldl xor ⟨0, 0⟩

-- `fRust`, `evalRust` and `row13` are computable forms of `F`, `eval` and `chainRow`. A theorem makes
-- each equal to its definition in the Lean model, so a change of that definition breaks its vector.
attribute [local instance] digestAdd digestZero digestAddCommMonoid

theorem sum_rustTerms (g : C2.Term → Digest) : (rustTerms.map g).sum = ∑ T, g T := by
  rw [← List.sum_toFinset g (by decide : rustTerms.Nodup)]
  congr 1

/-- `fRust` is `F` of the Lean model. -/
theorem fRust_eq (x : Point) : fRust x = (F hashId seeds x).run := by
  rw [F_run, fRust, foldl_xor, sum_rustTerms, zero_eq, zero_add]

/-- `evalRust` is `eval` of the Lean model. -/
theorem evalRust_eq (keys : Keys C2) (i : C2.Party) (J : C2.Quorum) (x : Point) (message : Message) :
    evalRust keys i J x message = (eval hashId keys i J x message).run := by
  rw [eval_run]
  simp [evalRust, foldl_xor, zero_eq, sum_map_filter, sum_rustTerms, sum_parties, Finset.sum_filter]

/-! ## The tags, the points and the quorum -/

#guard rustTerms.map (fun T => T.1.sum fun j => 2 ^ j.val) = (vec "terms").map (·.toNat)
#guard tag "thlxmss-prf" = vec "tag_prf"
#guard tag "thlxmss-mask" = vec "tag_mask"
#guard xChain.bytes = vec "x_chain_bottom_e_13_2"
#guard xTop.bytes = vec "x_chain_top_7_57_0"
#guard xRnd.bytes = vec "x_rnd_bottom_e"
#guard quorumBytes J02 = vec "quorum_bits_0_2"

/-! ## The threshold PRF -/

#guard prfHashInput (seeds (term p0)) xChain = vec "prf_input_seed0_x_chain"
#guard (hashId.prf (seeds (term p0)) xChain).run = digestAt "prf_term_0_x_chain"
#guard (hashId.prf (seeds (term p1)) xChain).run = digestAt "prf_term_1_x_chain"
#guard (hashId.prf (seeds (term p2)) xChain).run = digestAt "prf_term_2_x_chain"
#guard fRust xChain = digestAt "f_x_chain"
#guard fRust xTop = digestAt "f_x_top"
#guard fRust xRnd = digestAt "f_x_rnd"
#guard fRust (.randomizer .top 1) = digestAt "f_x_rnd_top_1"

/-! ## The masks and the parts -/

#guard maskHashInput (seedAt "k_02") xChain message J02 = vec "mask_input_k02_x_chain"
#guard (hashId.mask (seedAt "k_02") xChain message J02).run = digestAt "mask_k02_x_chain"
#guard evalRust (keys p0) p0 J02 xChain message = digestAt "eval_0_x_chain"
#guard evalRust (keys p2) p2 J02 xChain message = digestAt "eval_2_x_chain"
#guard combine J02 (fun i => evalRust (keys i) i J02 xChain message) = fRust xChain

/-! ## The commitment and `R_0` -/

#guard lanesBytes (commitmentLanes publicParam e (fRust xRnd)) = vec "commitment_input"
#guard (commitment hashId publicParam e (fRust xRnd)).run = digestAt "commitment"
#guard lanesBytes (baseLanes publicParam .bottom e (fRust xRnd) message.toArray) = vec "base_input"
#guard (keccak256Lanes (baseLanes publicParam .bottom e (fRust xRnd) message.toArray)).bytes.toList =
  vec "base_full"

/-! ## A row of `cpk` and the leaf -/

def f13 (position : Nat) (h : position < CHAIN_LENGTH := by decide) : Digest :=
  fRust (.chain .bottom e ⟨13, by decide⟩ ⟨position, h⟩)

#guard f13 2 = digestAt "f_x_e_13_2"
#guard f13 0 = digestAt "f_x_e_13_0" ∧ f13 1 = digestAt "f_x_e_13_1"

/-- The row of chain 13 of key `e` as `chainRow` computes it, with the PRF values of the Rust
code. -/
def row13 : Digest × Digest × Digest := Id.run do
  let y₁ ← chainStep hashId.lanes publicParam .bottom e ⟨13, by decide⟩ ⟨0, by decide⟩ (f13 0)
  let y₂ ← chainStep hashId.lanes publicParam .bottom e ⟨13, by decide⟩ ⟨1, by decide⟩ y₁
  let y₃ ← chainStep hashId.lanes publicParam .bottom e ⟨13, by decide⟩ ⟨2, by decide⟩ y₂
  return (xor y₁ (f13 1), xor y₂ (f13 2), y₃)

/-- `row13` is `chainRow` of the Lean model. -/
theorem row13_eq : row13 = (chainRow hashId publicParam seeds e ⟨13, by decide⟩).run := by
  simp only [row13, f13, fRust_eq, chainRow, Id.run_bind, Id.run_pure]

#guard row13 = (digestAt "cpk_row_13", digestAt "cpk_row_13" 16, digestAt "cpk_row_13" 32)

def ends : Vector Digest V := splitDigests V ⟨(vec "cpk_ends").toArray⟩ 0

#guard (otsLeafHash hashId.lanes publicParam .bottom e ends).run = digestAt "leaf_e"

/-! ## The signature of the quorum -/

def randomizer : Randomizer := digestAt "signature"
def chainValues : Vector Digest V := splitDigests V ⟨(vec "signature").toArray⟩ 16
def trial : Nat := (Lanes2.read ⟨(vec "trial" ++ List.replicate 8 0).toArray⟩ 0).lo.toNat

#guard randomizer = trialRandomizer (digestAt "base_full") trial
#guard (messageDigest hashId.lanes publicParam .bottom e message.toArray randomizer).run =
  digestAt "message_digest"
#guard (codeword? (digestAt "message_digest")).map (fun x => x.toList.map fun d => d.val.toUInt8) =
  some (vec "codeword")

/-- The codeword of the signature. -/
def x : Vector (Fin CHAIN_LENGTH) V := ((codeword? (digestAt "message_digest")).getD (Vector.replicate V ⟨0, by decide⟩))

-- `Combine'` unmasks the row of chain 13 at position 2 with `F(x_{13, 2})`.
#guard x[13].val = 2 ∧ chainValues[13] = unmask row13 x[13] (f13 2)
-- Each chain at position 3 gives its end.
#guard (List.finRange V).all fun l => x[l].val != 3 || chainValues[l] == ends[l]
-- The Rust signature verifies in leanXMSS against the leaf of key `e`.
#guard (otsLeaf hashId.lanes publicParam .bottom e message.toArray randomizer chainValues).run =
  some (digestAt "leaf_e")

/-! ## A Merkle node -/

-- Node `0x8000` at level 1 of the bottom layer, the parent of the first two keys of bottom tree 1.
#guard (nodeHash hashId.lanes publicParam .bottom ⟨1, 0x8000⟩ (digestAt "node_children")
  (digestAt "node_children" 16)).run = digestAt "node_1_8000"

/-! ## A top signature over a 16-byte root -/

/-- The root that top key 1 signs, the node above. -/
def root : Digest := digestAt "node_1_8000"

/-- The ends of the chains of top key 1, from the PRF values of the Lean seeds. -/
def topEnds : Vector Digest V := Vector.ofFn fun i =>
  (chain hashId.lanes publicParam .top 1 i 0 (CHAIN_LENGTH - 1) (by decide) (fRust (.chain .top 1 i ⟨0, by decide⟩))).run

theorem topEnds_eq : topEnds = (chainEnds hashId publicParam seeds .top 1).run := by
  refine Vector.ext fun i hi => ?_
  simp only [topEnds, chainEnds, Id.run_bind, HashSig.ofFnInOrder_run, Vector.getElem_ofFn, fRust_eq]
  rw [chainStarts_thresholdPrf]

#guard (otsLeafHash hashId.lanes publicParam .top 1 topEnds).run = digestAt "leaf_top_1"

/-- The full hash of `R_0` of top key 1 over the root. -/
def topBase : Lanes4 := keccak256Lanes (baseLanes publicParam .top 1 (fRust (.randomizer .top 1)) root.toArray)

theorem topBase_eq : topBase = (thresholdPrf hashId seeds publicParam (.rnd .top 1) root.toArray).run := by
  rw [thresholdPrf_rnd, Id.run_bind, ← fRust_eq]
  rfl

#guard topBase.bytes.toList = vec "top_base_full"

def topRandomizer : Randomizer := digestAt "top_signature"
def topChainValues : Vector Digest V := splitDigests V ⟨(vec "top_signature").toArray⟩ 16
def topTrial : Nat := (Lanes2.read ⟨(vec "top_trial" ++ List.replicate 8 0).toArray⟩ 0).lo.toNat

#guard topRandomizer = trialRandomizer (halfOf 0 topBase) topTrial
-- The Rust top signature verifies in leanXMSS against the leaf of top key 1.
#guard (otsLeaf hashId.lanes publicParam .top 1 root.toArray topRandomizer topChainValues).run =
  some (digestAt "leaf_top_1")

end ThresholdLeanXmss.Tsig.Vectors
