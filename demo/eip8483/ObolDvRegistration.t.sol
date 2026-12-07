// SPDX-License-Identifier: MIT
pragma solidity ^0.8.13;

import "forge-std/Test.sol";

// A registration whose proof of possession was made by a dealerless 2-of-3 threshold leanXMSS key (tlxmss): the
// cluster signed leaf 0 in two PRAWNS rounds. It runs against the validator registration contract's runtime code.
contract ObolDvRegistrationTest is Test {
  address constant addr = address(0x8483);

  function setUp() public {
    vm.etch(addr, vm.parseBytes(string.concat("0x", vm.readFile("bytecode/pq_validator_registrations/main.hex"))));
    vm.chainId(0x7a69);
  }

  function request() internal view returns (bytes memory) {
    return vm.parseBytes(string.concat("0x", vm.readFile("test/vectors/obol_dv_registration.hex")));
  }

  function fee() internal returns (uint256) {
    (bool ok, bytes memory out) = addr.call("");
    assertTrue(ok, "fee getter");
    return abi.decode(out, (uint256));
  }

  function testThresholdProofRegisters() public {
    bytes memory req = request();
    assertEq(req.length, 1668);
    vm.recordLogs();
    (bool ok,) = addr.call{value: fee()}(req);
    assertTrue(ok, "the contract rejected the threshold proof of possession");
    // The contract's record is an anonymous log (LOG0); from Amsterdam the fee transfer adds an EIP-7708 log too.
    Vm.Log[] memory logs = vm.getRecordedLogs();
    bytes memory expected = abi.encodePacked(address(this)); // source address ++ BLS pubkey ++ pq_data
    for (uint256 i = 0; i < 112; i++) expected = abi.encodePacked(expected, req[i]);
    uint256 records;
    for (uint256 i = 0; i < logs.length; i++) {
      if (logs[i].emitter == addr && logs[i].topics.length == 0) {
        assertEq(logs[i].data, expected);
        records++;
      }
    }
    assertEq(records, 1, "one record");
  }

  function testTamperedThresholdProofIsRejected() public {
    bytes memory req = request();
    req[112 + 4 + 16 + 5] ^= 0x01; // a byte of the first chain value
    uint256 f = fee();
    (bool ok,) = addr.call{value: f}(req);
    assertFalse(ok, "a tampered proof was accepted");
  }

  function testOtherChainIsRejected() public {
    bytes memory req = request();
    vm.chainId(1);
    uint256 f = fee();
    (bool ok,) = addr.call{value: f}(req);
    assertFalse(ok, "a proof for another chain was accepted");
  }
}
