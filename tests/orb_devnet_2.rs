//! Live vectors from orb-devnet-2 (consensus-specs orbit-measurements-v1.7.5 `3da78e0f`), whose clients sign with
//! leanVM 0.27 keys through eth-xmss-vrf 0.7.0: the signatures of a finalized attestation verify with this library's
//! leanXMSS verifier, and the block's randao reveal with the spec's VRF check. leanVM 0.27 changed the proof system,
//! not the signature scheme, so a threshold key from this library signs what those clients verify.
//! `testdata/orb-devnet-2/vectors.json` holds the vectors and their source.

use serde_json::Value;

fn vectors() -> Value {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/testdata/orb-devnet-2/vectors.json");
    serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap()
}

fn bytes(v: &Value) -> Vec<u8> {
    hex::decode(v.as_str().unwrap()).unwrap()
}

#[test]
fn live_attestation_signatures_verify() {
    let v = vectors();
    let att = &v["attestation"];
    let msg = bytes(&att["signing_message"]);
    assert_eq!(msg.len(), 40);
    let sigs = att["signatures"].as_array().unwrap();
    assert!(!sigs.is_empty());
    for s in sigs {
        let pk = bytes(&s["pubkey"]);
        let sig = bytes(&s["signature"]);
        assert!(
            tlxmss::wots::verify(&pk, &msg, &sig),
            "validator {}",
            s["validator_index"]
        );
        // The signature binds the message and the key.
        let mut other = msg.clone();
        other[0] ^= 1;
        assert!(!tlxmss::wots::verify(&pk, &other, &sig));
    }
    // One validator's signature does not verify for another's key.
    let (a, b) = (&sigs[0], &sigs[1]);
    assert!(!tlxmss::wots::verify(
        &bytes(&b["pubkey"]),
        &msg,
        &bytes(&a["signature"])
    ));
}

#[test]
fn live_randao_vrf_proof_verifies() {
    let v = vectors();
    let r = &v["randao"];
    let root: lean_vrf::VrfValue = bytes(&r["vrf_root"]).try_into().unwrap();
    let values: Vec<lean_vrf::VrfValue> = r["proof"]
        .as_array()
        .unwrap()
        .iter()
        .map(|x| bytes(x).try_into().unwrap())
        .collect();
    let proof: lean_vrf::VrfProof = values.try_into().unwrap();
    let slot = r["slot"].as_u64().unwrap();
    assert!(lean_vrf::verify_vrf_proof(&root, slot, &proof));
    assert!(!lean_vrf::verify_vrf_proof(&root, slot + 1, &proof));
}
