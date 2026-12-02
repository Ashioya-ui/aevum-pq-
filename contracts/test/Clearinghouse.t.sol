// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {VerigroundTest} from "./VerigroundTest.t.sol";
import {ActionCertificate, NettedBatchCertificate} from "../src/IVerigroundTypes.sol";

/// @title Clearinghouse suite (end-to-end integration)
/// @notice The full machine clearinghouse flow across all four
/// primitives, with a consistent agent state chain throughout:
///
///   0. TVL wiring: senior + junior tranches, agent collateral;
///   1. Category 2 — two opposing certified intents settle atomically
///      through the A2A dark pool (12 bps spread, zero AMM);
///   2. Category 1 — a prime-credit draw bounded by the certified
///      `maxLeverageBps`, its fee to the junior tranche, and repayment;
///   3. Category 4 — an agent-CDS on the same agent's slack pays out on a
///      fresher certificate reporting a breach;
///   4. Category 3 — the epoch compliance Merkle root is anchored and a
///      leaf inclusion proof verifies on-chain (proof-of-control);
///   5. the standalone `verifyAndSettle` commits a later certificate.
contract ClearinghouseTest is VerigroundTest {
    bytes32 internal constant ROOT_A1 = bytes32(uint256(0x001));
    bytes32 internal constant ROOT_A2 = bytes32(uint256(0x002));
    bytes32 internal constant ROOT_B1 = bytes32(uint256(0x003));

    uint256 internal constant SENIOR = 2_000_000e18;
    uint256 internal constant JUNIOR = 200_000e18;
    uint256 internal constant COLLATERAL = 1_000e18;
    uint256 internal constant NET_AMT = 10e18;

    address internal tokenW;
    address internal tokenU;

    function setUp() public {
        _deploySystems(500_000e18);
        _fund(LP_SENIOR, SENIOR, address(vault));
        _fund(LP_JUNIOR, JUNIOR, address(vault));
        vm.prank(LP_SENIOR);
        vault.depositSenior(SENIOR);
        vm.prank(LP_JUNIOR);
        vault.depositJunior(JUNIOR);
        _fund(AGENT_A, COLLATERAL, address(vault));
        vm.prank(AGENT_A);
        vault.depositCollateral(AGENT_A, COLLATERAL);
        tokenW = address(new ClearingToken("WETH", "WETH"));
        tokenU = address(new ClearingToken("USDC", "USDC"));
        // The A2A pair: A sells WETH, B sells USDC, both approve the guard.
        ClearingToken(tokenW).mint(AGENT_A, NET_AMT);
        ClearingToken(tokenU).mint(AGENT_B, NET_AMT);
        vm.prank(AGENT_A);
        ClearingToken(tokenW).approve(address(guard), type(uint256).max);
        vm.prank(AGENT_B);
        ClearingToken(tokenU).approve(address(guard), type(uint256).max);
        // The CDS seller covers the agent's full notional.
        _fund(CDS_SELLER, 250e18, address(cds));
        _fund(CDS_BUYER, 2.5e18, address(cds));
    }

    function test_full_clearinghouse_flow() public {
        // -------- 1. A2A dark pool netting (Category 2) --------
        ActionCertificate memory certA = _midCert(AGENT_A, 0, bytes32(0), ROOT_A1);
        ActionCertificate memory certB = _midCert(AGENT_B, 0, bytes32(0), ROOT_B1);
        NettedBatchCertificate memory batch = NettedBatchCertificate({
            signerEpoch: EPOCH,
            nonce: 1,
            deadline: type(uint64).max,
            agentA: AGENT_A,
            agentB: AGENT_B,
            tokenA: tokenW,
            tokenB: tokenU,
            amountA: NET_AMT,
            amountB: NET_AMT,
            nettingFeeBps: 12,
            intentADigest: _certDigest(certA),
            intentBDigest: _certDigest(certB),
            stateRootA: ROOT_A1,
            stateRootB: ROOT_B1
        });
        guard.settleNettedBatch(
            batch, _signBatch(batch), certA, _sign(certA), certB, _sign(certB)
        );
        assertEq(ClearingToken(tokenW).balanceOf(AGENT_B), NET_AMT - 0.006e18);
        assertEq(ClearingToken(tokenU).balanceOf(AGENT_A), NET_AMT - 0.006e18);
        assertEq(guard.agentStateRoot(AGENT_A), ROOT_A1);

        // -------- 2. Prime credit (Category 1), chained after the batch --------
        // The agent's chain is now at nonce 1 / ROOT_A1; the credit
        // certificate continues it exactly. v0.2: the certificate signs
        // the draw volume (1_000e18) and its maturity (30 days).
        ActionCertificate memory credit =
            _cert(AGENT_A, 1, ROOT_A1, ROOT_A2, 9375, 45_156, 1_000e18, uint64(block.timestamp + 30 days));
        guard.executePrimeCredit(credit, _sign(credit), 1_000e18);
        assertEq(guard.agentStateRoot(AGENT_A), ROOT_A2);
        assertEq(guard.agentNonce(AGENT_A), 2);
        uint256 fee = (1_000e18 * 6) / 10_000;
        assertEq(vault.debtOf(AGENT_A), 1_000e18 + fee);
        assertEq(token.balanceOf(AGENT_A), 1_000e18); // the drawn principal
        // Repayment: fee → juniors, principal → seniors, debt cleared.
        _fund(AGENT_A, 1_000e18 + fee, address(vault));
        uint256 juniorBefore = vault.juniorAssets();
        vm.prank(AGENT_A);
        vault.repay(AGENT_A, 1_000e18 + fee);
        assertEq(vault.debtOf(AGENT_A), 0);
        assertEq(vault.juniorAssets(), juniorBefore + fee);
        assertEq(vault.seniorAssets(), SENIOR);

        // -------- 3. Agent CDS on the same agent's slack (Category 4) --------
        vm.prank(CDS_SELLER);
        uint256 cdsId = cds.sellProtection(AGENT_A, 250e18, 9_900, 100, 7 days);
        vm.prank(CDS_BUYER);
        cds.buyProtection(cdsId);
        // A fresh certificate (nonce 2, chaining from ROOT_A2) reports the
        // agent drifted low: slack 4_000 bps < strike 9_900.
        ActionCertificate memory drift = _cert(
            AGENT_A, 2, ROOT_A2, bytes32(uint256(0x004)), 4_000, 16_400, VOLUME, 0
        );
        vm.prank(CDS_BUYER);
        cds.triggerBreach(cdsId, drift, _sign(drift));
        // v0.2 pull-based payouts: the buyer claims the breach notional.
        vm.prank(CDS_BUYER);
        cds.claimBreachPayout(cdsId);
        assertEq(token.balanceOf(CDS_BUYER), 250e18); // paid from full collateral

        // -------- 4. Compliance anchoring + Merkle inclusion (Category 3) --------
        // A two-leaf epoch ledger: root = H(H(l0, l1)) — balanced keccak
        // Merkle exactly like the off-chain attestation::Ledger.
        bytes32 l0 = keccak256("leaf-accepted-0");
        bytes32 l1 = keccak256("leaf-refused-1");
        bytes32 root = keccak256(abi.encodePacked(l0, l1));
        vm.prank(address(this));
        guard.anchorComplianceRoot(AGENT_A, root);
        // Inclusion proof for index 1: sibling l0, index path 1 → right.
        bytes32[] memory proof = new bytes32[](1);
        proof[0] = l0;
        assertTrue(guard.verifyComplianceLeaf(AGENT_A, l1, 1, proof));
        // The wrong leaf does not verify.
        assertFalse(guard.verifyComplianceLeaf(AGENT_A, l0, 1, proof));
        // The wrong index does not verify (index-bound check).
        assertFalse(guard.verifyComplianceLeaf(AGENT_A, l1, 0, proof));

        // -------- 5. Standalone certified settlement continues the chain --------
        // The breach-reporting certificate never settled on-chain, so the
        // on-chain chain is still at nonce 2 / ROOT_A2; settling it here
        // commits the drift report and advances the chain cleanly.
        guard.verifyAndSettle(drift, _sign(drift), 0);
        assertEq(guard.agentStateRoot(AGENT_A), bytes32(uint256(0x004)));
        assertEq(guard.agentNonce(AGENT_A), 3);
    }

    /// @notice The whole integration is idempotent against replay: a
    /// second settlement of the same batch digest reverts.
    function test_batch_replay_reverts_after_full_flow() public {
        ActionCertificate memory certA = _midCert(AGENT_A, 0, bytes32(0), ROOT_A1);
        ActionCertificate memory certB = _midCert(AGENT_B, 0, bytes32(0), ROOT_B1);
        NettedBatchCertificate memory batch = NettedBatchCertificate({
            signerEpoch: EPOCH,
            nonce: 1,
            deadline: type(uint64).max,
            agentA: AGENT_A,
            agentB: AGENT_B,
            tokenA: tokenW,
            tokenB: tokenU,
            amountA: NET_AMT,
            amountB: NET_AMT,
            nettingFeeBps: 12,
            intentADigest: _certDigest(certA),
            intentBDigest: _certDigest(certB),
            stateRootA: ROOT_A1,
            stateRootB: ROOT_B1
        });
        bytes memory batchSig = _signBatch(batch);
        guard.settleNettedBatch(batch, batchSig, certA, _sign(certA), certB, _sign(certB));
        vm.expectRevert();
        guard.settleNettedBatch(batch, batchSig, certA, _sign(certA), certB, _sign(certB));
    }
}

/// @notice Minimal ERC20 for the two-sided netting flow.
contract ClearingToken {
    string public name;
    string public symbol;
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;

    constructor(string memory n, string memory s) {
        name = n;
        symbol = s;
    }

    function mint(address to, uint256 amount) external {
        balanceOf[to] += amount;
    }

    function approve(address spender, uint256 amount) external returns (bool) {
        allowance[msg.sender][spender] = amount;
        return true;
    }

    function transferFrom(address from, address to, uint256 amount) external returns (bool) {
        require(allowance[from][msg.sender] >= amount, "insufficient allowance");
        allowance[from][msg.sender] -= amount;
        balanceOf[from] -= amount;
        balanceOf[to] += amount;
        return true;
    }
}
