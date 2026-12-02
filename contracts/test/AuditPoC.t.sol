// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {console2} from "forge-std/console2.sol";
import {IERC20} from "@openzeppelin/contracts/token/ERC20/IERC20.sol";
import {ParametricGuard} from "../src/ParametricGuard.sol";
import {PrimeCreditVault} from "../src/PrimeCreditVault.sol";
import {AgentCDSMarket} from "../src/AgentCDSMarket.sol";
import {UnderwriterKeyManager} from "../src/UnderwriterKeyManager.sol";
import {MockToken} from "../src/mocks/MockToken.sol";
import {
    ActionCertificate,
    NettedBatchCertificate,
    IParametricGuard
} from "../src/IVerigroundTypes.sol";
import {VerigroundTest} from "./VerigroundTest.t.sol";

/// @title AuditPoC
/// @notice Pre-mainnet adversarial audit PoCs (VERIGROUND v0.1 → v0.2),
/// now the permanent exploit-regression suite. Every `test_POC_*` asserts
/// the SECURE post-fix behavior: all 13 FAILED against the vulnerable
/// v0.1 code (proof captured in
/// `deploy/records/audit-poc-pre-fix.txt`) and all PASS after the v0.2
/// remediation. Findings are numbered AUD-xx; the mapping to file:line
/// lives in the audit report ledger.
///
/// Findings locked here:
///  AUD-01  ParametricGuard.verifyAndSettle — `amountIn` was not bound by
///           the certificate: any relayer could pull a fee on an
///           attacker-chosen volume up to the agent's full allowance.
///           Fix: the certificate signs `volume`; settlements above it
///           revert with `VolumeExceedsCertificate`.
///  AUD-02  executePrimeCredit maturity griefing — fix: the signed
///           maturity must be in the future (`MaturityNotFuture`).
///  AUD-03  maturity = u64::MAX never-default evasion — fix: bounded by
///           `MATURITY_MAX_TERM` (365 days).
///  AUD-04  second draw overwrote `dueAt` — fix: one line per agent
///           (`OutstandingDebt`).
///  AUD-05  PrimeCreditVault reentrancy surface (ERC-777/1363 hooks) —
///           fix: `ReentrancyGuard` on every state-mutating entry point.
///  AUD-06  fee-on-transfer tokens locked redemptions — fix: balance-
///           delta crediting (`_pull`).
///  AUD-07  balanceOf-based TVL was donation-inflatable — fix:
///           accounting TVL (senior + junior + collateral).
///  AUD-08  registerSigner epoch regression resurrected dead certs —
///           fix: strictly monotone epochs.
///  AUD-09  tokenA == tokenB wash batch — fix: `SameTokenBatch`.
///  AUD-10  zero-amount leg batch — fix: `ZeroAmountLeg`.
///  AUD-11  blacklisted CDS buyer bricked the breach payout — fix:
///           pull-based claims (`claimBreachPayout` / `claimSellerPayout`).
///  AUD-12  setGuard accepted the zero address — fix: `ZeroAddress`.
///  AUD-13  instant risk-cap governance — fix: `queueGovernance` +
///           2-day `GOVERNANCE_DELAY` + `executeGovernance`.
contract AuditPoCTest is VerigroundTest {
    bytes32 internal constant ROOT_1 = keccak256("root-1");
    bytes32 internal constant ROOT_2 = keccak256("root-2");
    bytes32 internal constant ROOT_A1 = keccak256("root-a1");
    bytes32 internal constant ROOT_B1 = keccak256("root-b1");

    address internal attacker = makeAddr("attacker");

    function setUp() public {
        _deploySystems(500_000e18);
    }

    // ------------------------------------------------------------------
    // AUD-01: unbounded certificate-driven `safeTransferFrom`
    // ------------------------------------------------------------------

    function test_POC_A01_unboundedAmountInDrainsAgentAllowance() public {
        // The agent holds 1_000e18 and has approved the guard
        // (max allowance, as any settlement flow requires).
        _fund(AGENT_A, 1_000e18, address(guard));

        // A certificate for the agent's next action (slack 0 → feeBps 25)
        // with a certified volume of 10e18 — e.g. intercepted from the
        // relayer or a stale-but-unsettled cert.
        ActionCertificate memory c =
            _cert(AGENT_A, 0, bytes32(0), ROOT_1, 0, 45_156, 10e18, 0);
        bytes memory sig = _sign(c);

        // SECURE behavior: settling a fee on a volume that was never
        // certified (the agent's ENTIRE balance) must revert — the
        // vulnerable code charged 25 bps on the attacker-chosen
        // 1_000e18 (2.5e18 pulled from the agent with a public cert).
        vm.prank(attacker);
        vm.expectRevert(
            abi.encodeWithSelector(ParametricGuard.VolumeExceedsCertificate.selector, 10e18, 1_000e18)
        );
        guard.verifyAndSettle(c, sig, 1_000e18);

        // The certified volume itself still settles and charges exactly
        // 25 bps of 10e18.
        uint256 feeToBefore = token.balanceOf(feeTo);
        vm.prank(attacker);
        guard.verifyAndSettle(c, sig, 10e18);
        assertEq(token.balanceOf(feeTo) - feeToBefore, 0.025e18);
    }

    // ------------------------------------------------------------------
    // AUD-02: caller-chosen maturity — instant default griefing
    // ------------------------------------------------------------------

    function _creditFixture(address agent) internal {
        _fund(LP_SENIOR, 1_000_000e18, address(vault));
        vm.prank(LP_SENIOR);
        vault.depositSenior(1_000_000e18);
        _fund(agent, 1_000e18, address(vault));
        vm.prank(agent);
        vault.depositCollateral(agent, 1_000e18);
    }

    function test_POC_A02_instantMaturityGriefSeizesCollateral() public {
        _creditFixture(AGENT_A);
        // The attacker settles the draw with a signed maturity AT the
        // execution timestamp, then immediately liquidates the agent.
        ActionCertificate memory c = _cert(
            AGENT_A, 0, bytes32(0), ROOT_1, 9375, 45_156, 100e18, uint64(block.timestamp)
        );
        bytes memory sig = _sign(c);

        // SECURE behavior: a maturity at (or before) the execution
        // timestamp must be refused.
        vm.prank(attacker);
        vm.expectRevert(
            abi.encodeWithSelector(ParametricGuard.MaturityNotFuture.selector, uint64(block.timestamp))
        );
        guard.executePrimeCredit(c, sig, 100e18);
    }

    // ------------------------------------------------------------------
    // AUD-03: maturity = u64::MAX — default evasion forever
    // ------------------------------------------------------------------

    function test_POC_A03_maxMaturityEvasion() public {
        _creditFixture(AGENT_A);
        // The never-maturing line: the debt could never be liquidated.
        ActionCertificate memory c =
            _cert(AGENT_A, 0, bytes32(0), ROOT_1, 9375, 45_156, 100e18, type(uint64).max);
        bytes memory sig = _sign(c);

        // SECURE behavior: a maturity beyond MATURITY_MAX_TERM (365 days)
        // must be refused.
        vm.prank(attacker);
        vm.expectRevert(
            abi.encodeWithSelector(
                ParametricGuard.MaturityTermTooLong.selector, 365 days, type(uint64).max
            )
        );
        guard.executePrimeCredit(c, sig, 100e18);
    }

    // ------------------------------------------------------------------
    // AUD-04: second draw silently overwrites the earlier dueAt
    // ------------------------------------------------------------------

    function test_POC_A04_secondDrawExtendsDueAt() public {
        _creditFixture(AGENT_A);
        // First draw matures in 30 days (the certificate signs it).
        ActionCertificate memory first = _cert(
            AGENT_A, 0, bytes32(0), ROOT_1, 9375, 45_156, 100e18, uint64(block.timestamp + 30 days)
        );
        guard.executePrimeCredit(first, _sign(first), 100e18);

        // A second, longer line is attempted while the first is
        // outstanding — the vulnerable settlement overwrote `dueAt` and
        // silently pushed the default window from 30 to 365 days.
        ActionCertificate memory second = _cert(
            AGENT_A, 1, ROOT_1, ROOT_2, 9375, 45_156, 100e18, uint64(block.timestamp + 365 days)
        );

        // SECURE behavior: stacking a second line on an outstanding one
        // must be refused.
        vm.expectRevert(
            abi.encodeWithSelector(ParametricGuard.OutstandingDebt.selector, vault.debtOf(AGENT_A))
        );
        guard.executePrimeCredit(second, _sign(second), 100e18);
        assertEq(vault.dueAt(AGENT_A), uint64(block.timestamp + 30 days));
    }

    // ------------------------------------------------------------------
    // AUD-05: reentrancy surface on PrimeCreditVault.repay (hook token)
    // ------------------------------------------------------------------

    function test_POC_A05_hookTokenReentersRepay() public {
        HookToken hookToken = new HookToken();
        PrimeCreditVault vlt = new PrimeCreditVault(IERC20(address(hookToken)));
        StubGuard stub = new StubGuard();
        vlt.setGuard(IParametricGuard(address(stub)));
        address agent = makeAddr("agent");
        ReentrantAttacker reentrant = new ReentrantAttacker(vlt, hookToken, agent);
        address lp = makeAddr("lp");

        // Fund the senior tranche, collateralize the agent and open a
        // credit line (fee 10e18).
        hookToken.mint(lp, 1_000e18);
        vm.prank(lp);
        hookToken.approve(address(vlt), type(uint256).max);
        vm.prank(lp);
        vlt.depositSenior(1_000e18);
        hookToken.mint(agent, 1_000e18);
        vm.prank(agent);
        hookToken.approve(address(vlt), type(uint256).max);
        vm.prank(agent);
        vlt.depositCollateral(agent, 1_000e18);
        stub.draw(vlt, agent, 100e18, 10e18, uint64(block.timestamp + 30 days));
        assertEq(vlt.debtOf(agent), 110e18);

        // Arm the hook: any transferFrom into the vault re-enters repay.
        hookToken.setHook(address(reentrant));
        hookToken.mint(address(reentrant), 1_000e18);
        vm.prank(address(reentrant));
        hookToken.approve(address(vlt), type(uint256).max);

        // SECURE behavior: the re-entrant repay call from inside the
        // ERC-777/1363-style hook MUST be rejected (reentrancy guard).
        vm.prank(address(reentrant));
        vlt.repay(agent, 10e18);
        assertTrue(reentrant.reentryAttempted(), "hook must have fired");
        assertTrue(reentrant.reentryReverted(), "re-entrant repay must be reverted by the guard");
    }

    // ------------------------------------------------------------------
    // AUD-06: fee-on-transfer token locks depositors' funds
    // ------------------------------------------------------------------

    function test_POC_A06_feeOnTransferTokenLocksRedemption() public {
        FeeOnTransferToken fot = new FeeOnTransferToken();
        PrimeCreditVault vlt = new PrimeCreditVault(IERC20(address(fot)));
        address lp = makeAddr("lp");

        fot.mint(lp, 100e18);
        vm.prank(lp);
        fot.approve(address(vlt), type(uint256).max);

        // SECURE behavior: the vault must credit the RECEIVED amount (99e18
        // after the 1% token fee), so a full redemption never reverts.
        vm.prank(lp);
        vlt.depositSenior(100e18);
        assertEq(vlt.seniorAssets(), 99e18, "must credit the received (post-fee) amount");

        uint256 shares = vlt.seniorSharesOf(lp);
        vm.prank(lp);
        vlt.redeemSenior(shares);
        assertEq(fot.balanceOf(lp), 98.01e18); // the token itself charges 1% on the way out too
    }

    // ------------------------------------------------------------------
    // AUD-07: balanceOf-based TVL is donation-inflatable
    // ------------------------------------------------------------------

    function test_POC_A07_tvlDonationSkewsPayoutCaps() public {
        uint256 tvlBefore = vault.tvl();

        // SECURE behavior: a direct token donation (not a deposit) must
        // NOT change the accounting TVL that drives the payout risk caps.
        token.mint(address(0xBEEF), 5_000_000e18);
        vm.prank(address(0xBEEF));
        token.transfer(address(vault), 5_000_000e18);
        assertEq(vault.tvl(), tvlBefore, "TVL must be accounting-based, not balanceOf-based");
    }

    // ------------------------------------------------------------------
    // AUD-08: epoch regression resurrects dead certificates
    // ------------------------------------------------------------------

    function test_POC_A08_registerSignerEpochRegression() public {
        // The signer is registered at epoch 1, then rotated (epoch 2).
        keys.rotateSigner(signer, signer);
        assertFalse(keys.isValidUnderwriter(signer, 1), "rotation must kill epoch 1");

        // SECURE behavior: re-registering the signer at an epoch that is
        // NOT strictly newer must be refused — it would resurrect every
        // dead epoch-1 certificate (revocation-by-rotation is void).
        vm.expectRevert();
        keys.registerSigner(signer, 1);
    }

    // ------------------------------------------------------------------
    // AUD-09 / AUD-10: degenerate netted batches
    // ------------------------------------------------------------------

    function test_POC_A09_sameTokenWashBatchIsRefused() public {
        _fund(AGENT_A, 1_000e18, address(guard));
        _fund(AGENT_B, 1_000e18, address(guard));

        ActionCertificate memory certA = _midCert(AGENT_A, 0, bytes32(0), ROOT_A1);
        ActionCertificate memory certB = _midCert(AGENT_B, 0, bytes32(0), ROOT_B1);

        // tokenA == tokenB: a "cross" of a token with itself is a pure
        // wash trade that still extracts the 12 bps netting spread.
        NettedBatchCertificate memory batch = NettedBatchCertificate({
            signerEpoch: EPOCH,
            nonce: 1,
            deadline: type(uint64).max,
            agentA: AGENT_A,
            agentB: AGENT_B,
            tokenA: address(token),
            tokenB: address(token),
            amountA: 100e18,
            amountB: 100e18,
            nettingFeeBps: 12,
            intentADigest: _certDigest(certA),
            intentBDigest: _certDigest(certB),
            stateRootA: ROOT_A1,
            stateRootB: ROOT_B1
        });

        // SECURE behavior: a same-token batch must be refused.
        vm.expectRevert();
        guard.settleNettedBatch(
            batch, _signBatch(batch), certA, _sign(certA), certB, _sign(certB)
        );
    }

    function test_POC_A10_zeroAmountLegBatchIsRefused() public {
        MockToken tokenU = new MockToken("Second Token", "TKN2", 1_000_000e18);
        _fund(AGENT_A, 1_000e18, address(guard));
        tokenU.mint(AGENT_B, 1_000e18);
        vm.prank(AGENT_B);
        tokenU.approve(address(guard), type(uint256).max);

        ActionCertificate memory certA = _midCert(AGENT_A, 0, bytes32(0), ROOT_A1);
        ActionCertificate memory certB = _midCert(AGENT_B, 0, bytes32(0), ROOT_B1);

        NettedBatchCertificate memory batch = NettedBatchCertificate({
            signerEpoch: EPOCH,
            nonce: 1,
            deadline: type(uint64).max,
            agentA: AGENT_A,
            agentB: AGENT_B,
            tokenA: address(token),
            tokenB: address(tokenU),
            amountA: 0,
            amountB: 0,
            nettingFeeBps: 12,
            intentADigest: _certDigest(certA),
            intentBDigest: _certDigest(certB),
            stateRootA: ROOT_A1,
            stateRootB: ROOT_B1
        });

        // SECURE behavior: zero-amount legs must be refused.
        vm.expectRevert();
        guard.settleNettedBatch(
            batch, _signBatch(batch), certA, _sign(certA), certB, _sign(certB)
        );
    }

    // ------------------------------------------------------------------
    // AUD-11: blacklisted CDS buyer bricks the breach payout
    // ------------------------------------------------------------------

    function test_POC_A11_blacklistedBuyerCannotBrickBreachPayout() public {
        BlacklistToken bl = new BlacklistToken();
        AgentCDSMarket cds = new AgentCDSMarket(IERC20(address(bl)), IParametricGuard(address(guard)));
        address seller = makeAddr("cds-seller");
        address buyer = makeAddr("cds-buyer");

        bl.mint(seller, 250e18);
        vm.prank(seller);
        bl.approve(address(cds), type(uint256).max);
        vm.prank(seller);
        uint256 id = cds.sellProtection(AGENT_A, 250e18, 9_900, 100, 7 days);
        bl.mint(buyer, 3e18); // premium ~ 1% of notional
        vm.prank(buyer);
        bl.approve(address(cds), type(uint256).max);
        vm.prank(buyer);
        cds.buyProtection(id);

        // The buyer gets blacklisted (USDC-style sanction list).
        bl.blacklist(buyer);

        // A valid breach certificate: slack 4_000 < strike 9_900.
        ActionCertificate memory drift = _cert(AGENT_A, 0, bytes32(0), ROOT_2, 4_000, 16_400, VOLUME, 0);

        // SECURE behavior: the breach settlement itself does NOT depend on
        // pushing tokens into a blacklisted account — the state machine
        // advances and the payout becomes claimable. (The vulnerable code
        // reverted the whole settlement on the blacklisted push.)
        vm.prank(makeAddr("relayer"));
        cds.triggerBreach(id, drift, _sign(drift));
        assertEq(cds.buyerClaim(id), 250e18);

        // The claim itself reverts while blacklisted (the token refuses) —
        // but the claimable balance is preserved, not lost.
        vm.prank(buyer);
        vm.expectRevert("BLK: blacklisted");
        cds.claimBreachPayout(id);
        assertEq(cds.buyerClaim(id), 250e18);

        // Once unblacklisted, the buyer claims successfully (the buyer's
        // remaining balance includes the unspent part of the 3e18 mint:
        // 3e18 − 2.5e18 premium + 250e18 payout).
        bl.unblacklist(buyer);
        vm.prank(buyer);
        cds.claimBreachPayout(id);
        assertEq(bl.balanceOf(buyer), 250.5e18);
    }

    // ------------------------------------------------------------------
    // AUD-12: setGuard accepts the zero address
    // ------------------------------------------------------------------

    function test_POC_A12_setGuardZeroAddressIsRefused() public {
        // A fresh vault (guard not yet wired): wiring the zero address as
        // the sole executor must be refused — it permanently bricks credit
        // execution (executeCreditLine becomes uncallable forever).
        PrimeCreditVault fresh = new PrimeCreditVault(token);
        vm.expectRevert();
        fresh.setGuard(IParametricGuard(address(0)));
    }

    // ------------------------------------------------------------------
    // AUD-13: instant parameter governance (demonstration)
    // ------------------------------------------------------------------

    function test_POC_A13_riskCapsAreTimelocked() public {
        // SECURE behavior: the guardian queues "100% of TVL per tx / 100%
        // rolling" — nothing applies until GOVERNANCE_DELAY (2 days) has
        // passed, and anyone may then execute the matured change.
        guard.queueGovernance(10_000, 10_000, 60, address(0), 2_500);
        assertEq(guard.payoutPerTxCapBps(), 100, "queued change must NOT apply instantly");

        // Executing before the delay must revert.
        vm.expectRevert(
            abi.encodeWithSelector(
                ParametricGuard.GovernanceTooEarly.selector,
                block.timestamp + guard.GOVERNANCE_DELAY()
            )
        );
        guard.executeGovernance();

        // After the delay, execution applies the queued change.
        vm.warp(block.timestamp + guard.GOVERNANCE_DELAY());
        guard.executeGovernance();
        assertEq(guard.payoutPerTxCapBps(), 10_000);
        assertEq(guard.rollingPayoutCapBps(), 10_000);
        assertEq(guard.payoutWindowLength(), 60);
    }
}

// ----------------------------------------------------------------------
// Audit mock tokens (minimal, deterministic)
// ----------------------------------------------------------------------

/// @dev ERC-20 with an after-transferFrom hook (ERC-777/1363-style
///      reentrancy surface).
contract HookToken {
    string public constant name = "HookToken";
    string public constant symbol = "HOOK";
    uint8 public constant decimals = 18;
    uint256 public totalSupply;
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;
    address public hook;

    event Transfer(address indexed from, address indexed to, uint256 value);
    event Approval(address indexed owner, address indexed spender, uint256 value);

    function mint(address to, uint256 amount) external {
        balanceOf[to] += amount;
        totalSupply += amount;
        emit Transfer(address(0), to, amount);
    }

    function setHook(address h) external {
        hook = h;
    }

    function approve(address spender, uint256 amount) external returns (bool) {
        allowance[msg.sender][spender] = amount;
        emit Approval(msg.sender, spender, amount);
        return true;
    }

    function transfer(address to, uint256 amount) external returns (bool) {
        _move(msg.sender, to, amount);
        return true;
    }

    function transferFrom(address from, address to, uint256 amount) external returns (bool) {
        uint256 allowed = allowance[from][msg.sender];
        require(allowed >= amount, "HOOK: insufficient allowance");
        allowance[from][msg.sender] = allowed - amount;
        _move(from, to, amount);
        // ERC-777/1363-style callback AFTER the balance update.
        if (hook != address(0)) {
            (bool ok,) = hook.call(
                abi.encodeWithSignature("onTokenTransfer(address,address,uint256)", from, to, amount)
            );
            ok; // the hook's failure must not mask the transfer
        }
        return true;
    }

    function _move(address from, address to, uint256 amount) internal {
        require(balanceOf[from] >= amount, "HOOK: insufficient balance");
        balanceOf[from] -= amount;
        balanceOf[to] += amount;
        emit Transfer(from, to, amount);
    }
}

/// @dev The attacker's hook: re-enters PrimeCreditVault.repay (a real
///      state-mutating amount, against the indebted agent) and records
///      whether the re-entrant call reverted.
contract ReentrantAttacker {
    PrimeCreditVault public immutable vault;
    HookToken public immutable token;
    address public immutable agent;
    bool public reentryAttempted;
    bool public reentryReverted;

    constructor(PrimeCreditVault v, HookToken t, address a) {
        vault = v;
        token = t;
        agent = a;
    }

    function onTokenTransfer(address, address, uint256) external returns (bool) {
        require(msg.sender == address(token), "HOOK: only token");
        if (!reentryAttempted) {
            reentryAttempted = true;
            // Re-entrant, state-mutating repay (1e18 against the debt fee).
            try vault.repay(agent, 1e18) {
                reentryReverted = false;
            } catch {
                reentryReverted = true;
            }
        }
        return true;
    }
}

/// @dev A fee-on-transfer token (1% burn on every transfer).
contract FeeOnTransferToken {
    string public constant name = "FeeOnTransferToken";
    string public constant symbol = "FOT";
    uint8 public constant decimals = 18;
    uint256 public totalSupply;
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;

    event Transfer(address indexed from, address indexed to, uint256 value);
    event Approval(address indexed owner, address indexed spender, uint256 value);

    function mint(address to, uint256 amount) external {
        balanceOf[to] += amount;
        totalSupply += amount;
        emit Transfer(address(0), to, amount);
    }

    function approve(address spender, uint256 amount) external returns (bool) {
        allowance[msg.sender][spender] = amount;
        emit Approval(msg.sender, spender, amount);
        return true;
    }

    function transfer(address to, uint256 amount) external returns (bool) {
        _move(msg.sender, to, amount);
        return true;
    }

    function transferFrom(address from, address to, uint256 amount) external returns (bool) {
        uint256 allowed = allowance[from][msg.sender];
        require(allowed >= amount, "FOT: insufficient allowance");
        allowance[from][msg.sender] = allowed - amount;
        _move(from, to, amount);
        return true;
    }

    function _move(address from, address to, uint256 amount) internal {
        require(balanceOf[from] >= amount, "FOT: insufficient balance");
        balanceOf[from] -= amount;
        uint256 fee = amount / 100; // 1% fee-on-transfer
        balanceOf[to] += amount - fee;
        emit Transfer(from, to, amount - fee);
    }
}

/// @dev An ERC-20 with a USDC-style blacklist.
contract BlacklistToken {
    string public constant name = "BlacklistToken";
    string public constant symbol = "BLK";
    uint8 public constant decimals = 18;
    uint256 public totalSupply;
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;
    mapping(address => bool) public blacklisted;

    event Transfer(address indexed from, address indexed to, uint256 value);
    event Approval(address indexed owner, address indexed spender, uint256 value);

    function mint(address to, uint256 amount) external {
        balanceOf[to] += amount;
        totalSupply += amount;
        emit Transfer(address(0), to, amount);
    }

    function blacklist(address account) external {
        blacklisted[account] = true;
    }

    function unblacklist(address account) external {
        blacklisted[account] = false;
    }

    function approve(address spender, uint256 amount) external returns (bool) {
        allowance[msg.sender][spender] = amount;
        emit Approval(msg.sender, spender, amount);
        return true;
    }

    function transfer(address to, uint256 amount) external returns (bool) {
        _move(msg.sender, to, amount);
        return true;
    }

    function transferFrom(address from, address to, uint256 amount) external returns (bool) {
        uint256 allowed = allowance[from][msg.sender];
        require(allowed >= amount, "BLK: insufficient allowance");
        allowance[from][msg.sender] = allowed - amount;
        _move(from, to, amount);
        return true;
    }

    function _move(address from, address to, uint256 amount) internal {
        require(!blacklisted[from] && !blacklisted[to], "BLK: blacklisted");
        require(balanceOf[from] >= amount, "BLK: insufficient balance");
        balanceOf[from] -= amount;
        balanceOf[to] += amount;
        emit Transfer(from, to, amount);
    }
}

/// @dev Minimal guard stub for vault-only fixtures: can execute one
///      credit line on demand (test-controlled).
contract StubGuard {
    function draw(
        PrimeCreditVault vault,
        address agent,
        uint256 principal,
        uint256 fee,
        uint64 maturity
    ) external {
        vault.executeCreditLine(agent, principal, fee, maturity);
    }
}
