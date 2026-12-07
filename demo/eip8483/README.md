# EIP-8483 registration from a threshold key, checked against the real contract

`obol_dv_registration.hex` is the 1,668-byte calldata `demo/prereg.py` wrote: a 2-of-3 tlxmss key's BLS pubkey
placeholder, XMSS pubkey, VRF root, and the proof of possession the cluster signed at leaf 0 (chain id 31337).

`ObolDvRegistration.t.sol` runs it against the validator registration contract of ethereum/sys-asm#60
(jsign/sys-asm `jsign/eip-8483-pq-registrations`, f4508ff). To run:

    git clone --branch jsign/eip-8483-pq-registrations https://github.com/jsign/sys-asm.git && cd sys-asm
    cp <this dir>/ObolDvRegistration.t.sol test/ && cp <this dir>/obol_dv_registration.hex test/vectors/
    forge test --match-contract ObolDvRegistrationTest      # Foundry >= 1.10.1 (Amsterdam)

Result (12-07): the contract accepts the registration and logs the 132-byte record; a tampered proof and the same
registration on another chain are rejected. The contract's own 159 tests pass in the same setup.
