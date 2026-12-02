// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {VerigroundTest} from "./VerigroundTest.t.sol";
import {ParametricGuard} from "../src/ParametricGuard.sol";
import {PrimeCreditVault} from "../src/PrimeCreditVault.sol";
import {ActionCertificate} from "../src/IVerigroundTypes.sol";

/// @title PrimeCreditVault suite (Category 1 — prime brokerage)
/// @notice Two-tier tranche accounting, the ≤ 5x undercollateralized
/// credit bound from `cert.maxLeverageBps`, the TVL payout caps (1% per
/// tx, 5% rolling), fee-first repayment, and the parameterized first-loss
/// waterfall with self-freeze attribution.
contract PrimeCreditVaultTest is VerigroundTest {
    bytes32 internal constant ROOT_1 = bytes32(uint256(0xC01));
    bytes32 internal constant ROOT_2 = bytes32(uint256(0xC02));

    uint256 internal constant SENIOR = 1_000_000e18;
    uint256 internal constant JUNIOR = 100_000e18;
    uint256 internal constant COLLATERAL = 1_000e18;

    function setUp() public {
        _deploySystems(250e18); // small self-freeze threshold for the default tests
        _fund(LP_SENIOR, SENIOR, address(vault));
        _fund(LP_JUNIOR, JUNIOR, address(vault));
        vm.prank(LP_SENIOR);
        vault.depositSenior(SENIOR);
        vm.prank(LP_JUNIOR);
        vault.depositJunior(JUNIOR);
        // The agent posts 1_000e18 collateral; at 5.0x the hard ceiling is
        // 5_000e18 of debt.
        _fund(AGENT_A, COLLATERAL, address(vault));
        vm.prank(AGENT_A);
        vault.depositCollateral(AGENT_A, COLLATERAL);
    }

    function _creditCert(
        address agent,
        uint64 nonce,
        bytes32 prev,
        bytes32 next,
        int64 leverage
    ) internal view returns (ActionCertificate memory) {
        // volume = max (these suites exercise the leverage/TVL bounds),
        // default maturity 30 days — the 7-day default tests override it.
        return _cert(agent, nonce, prev, next, 9375, leverage, type(uint256).max, uint64(block.timestamp + 30 days));
    }

    // ------------------------------------------------------------------
    // Tranches
    // ------------------------------------------------------------------

    function test_tranche_deposits_and_pro_rata_redemptions() public {
        _fund(LP_SENIOR, 500_000e18, address(vault));
        vm.prank(LP_SENIOR);
        vault.depositSenior(500_000e18);
        // TVL = 1.5M senior + 100k junior + 1k collateral.
        assertEq(vault.tvl(), 1_601_000e18);
        assertEq(vault.totalSeniorShares(), SENIOR + 500_000e18);
        // Pro-rata redemption (1:1 at inception, no growth/loss yet).
        vm.prank(LP_SENIOR);
        vault.redeemSenior(SENIOR / 2);
        assertEq(token.balanceOf(LP_SENIOR), 500_000e18);
        vm.prank(LP_JUNIOR);
        vault.redeemJunior(JUNIOR);
        assertEq(token.balanceOf(LP_JUNIOR), JUNIOR);
        assertEq(vault.seniorAssets(), SENIOR + 500_000e18 - SENIOR / 2);
        assertEq(vault.juniorAssets(), 0);
    }

    // ------------------------------------------------------------------
    // Credit bounds & caps
    // ------------------------------------------------------------------

    function test_prime_credit_draw_bounded_by_certificate_leverage() public {
        // leverage 45_156 bps (4.5156x): max draw = 1_000e18 · 45156/10^4
        // = 4_515.6e18. Drawing exactly the bound succeeds.
        ActionCertificate memory c = _creditCert(AGENT_A, 0, bytes32(0), ROOT_1, 45_156);
        uint256 maxDraw = (COLLATERAL * 45_156) / 10_000;
        guard.executePrimeCredit(c, _sign(c), maxDraw);
        assertEq(vault.debtOf(AGENT_A), maxDraw + (maxDraw * 6) / 10_000); // + fee 6 bps
        assertEq(token.balanceOf(AGENT_A), maxDraw);
        assertEq(guard.agentStateRoot(AGENT_A), ROOT_1);
        assertEq(guard.agentNonce(AGENT_A), 1);
    }

    function test_draw_above_certificate_leverage_is_refused() public {
        ActionCertificate memory c = _creditCert(AGENT_A, 0, bytes32(0), ROOT_1, 20_000); // 2x
        uint256 maxDraw = (COLLATERAL * 20_000) / 10_000;
        vm.expectRevert(
            abi.encodeWithSelector(
                ParametricGuard.LeverageCapExceeded.selector, maxDraw, maxDraw + 1
            )
        );
        guard.executePrimeCredit(c, _sign(c), maxDraw + 1);
    }

    function test_draw_above_hard_ceiling_is_refused_even_with_bad_cert() public {
        // A maliciously high leverage certificate cannot pass: the hard
        // 5.0x system ceiling is enforced regardless of the cert claim.
        ActionCertificate memory c = _creditCert(AGENT_A, 0, bytes32(0), ROOT_1, 60_000);
        vm.expectRevert(
            abi.encodeWithSelector(ParametricGuard.LeverageCapExceeded.selector, 0, 1)
        );
        guard.executePrimeCredit(c, _sign(c), 1);
    }

    function test_draw_above_one_percent_of_tvl_is_refused() public {
        // Collateral 10M → the 5x bound is 50M, far above the 1% of TVL
        // per-tx cap, so the TVL cap binds.
        _fund(AGENT_B, 10_000_000e18, address(vault));
        vm.prank(AGENT_B);
        vault.depositCollateral(AGENT_B, 10_000_000e18);
        ActionCertificate memory c = _creditCert(AGENT_B, 0, bytes32(0), ROOT_1, 50_000);
        uint256 perTxCap = (vault.tvl() * 100) / 10_000;
        vm.expectRevert(
            abi.encodeWithSelector(
                ParametricGuard.MaxPayoutPerTxExceeded.selector, perTxCap, perTxCap + 1
            )
        );
        guard.executePrimeCredit(c, _sign(c), perTxCap + 1);
    }

    function test_rolling_payout_cap_is_enforced() public {
        _fund(AGENT_B, 10_000_000e18, address(vault));
        vm.prank(AGENT_B);
        vault.depositCollateral(AGENT_B, 10_000_000e18);
        // The guardian tightens the rolling window cap to 1.5% of TVL —
        // now two per-tx-maximal draws cross it.
        // v0.2: timelocked governance — queue, mature, execute.
        guard.queueGovernance(100, 150, 1 days, address(0), 2_500);
        vm.warp(block.timestamp + guard.GOVERNANCE_DELAY());
        guard.executeGovernance();
        uint256 tvl0 = vault.tvl();
        uint256 perTxCap0 = (tvl0 * 100) / 10_000;
        ActionCertificate memory c0 = _creditCert(AGENT_B, 0, bytes32(0), ROOT_1, 50_000);
        guard.executePrimeCredit(c0, _sign(c0), perTxCap0);
        assertEq(guard.rollingPayout(), perTxCap0);
        // The first draw paid out principal, so the vault TVL (and with it
        // both caps) shrank — the second per-tx-maximal draw would put
        // more than 1.5% of the new TVL into the window. v0.2: one credit
        // line per agent, so the second draw comes from a fresh third
        // agent with enough collateral that only the rolling cap binds.
        address agentC = makeAddr("agent-c");
        _fund(agentC, 30_000e18, address(vault));
        vm.prank(agentC);
        vault.depositCollateral(agentC, 30_000e18);
        uint256 tvl1 = vault.tvl();
        uint256 perTxCap1 = (tvl1 * 100) / 10_000;
        uint256 rollingCap1 = (tvl1 * 150) / 10_000;
        ActionCertificate memory c1 = _creditCert(agentC, 0, bytes32(0), ROOT_2, 50_000);
        vm.expectRevert(
            abi.encodeWithSelector(
                ParametricGuard.RollingPayoutCapExceeded.selector,
                rollingCap1,
                perTxCap0 + perTxCap1
            )
        );
        guard.executePrimeCredit(c1, _sign(c1), perTxCap1);
    }

    // ------------------------------------------------------------------
    // Repayment & withdrawal locks
    // ------------------------------------------------------------------

    function test_repay_applies_fee_first_to_juniors() public {
        ActionCertificate memory c = _creditCert(AGENT_A, 0, bytes32(0), ROOT_1, 50_000);
        uint256 draw = 1_000e18; // max 5_000e18 at 5x
        guard.executePrimeCredit(c, _sign(c), draw);
        uint256 fee = (draw * 6) / 10_000; // slack 9375 → 6 bps
        assertEq(vault.debtFee(AGENT_A), fee);
        _fund(AGENT_A, draw + fee, address(vault));
        vm.prank(AGENT_A);
        vault.repay(AGENT_A, draw + fee);
        assertEq(vault.debtOf(AGENT_A), 0);
        assertEq(vault.juniorAssets(), JUNIOR + fee); // fee → junior income
        assertEq(vault.seniorAssets(), SENIOR); // principal returned
    }

    function test_collateral_withdrawal_is_locked_by_debt() public {
        ActionCertificate memory c = _creditCert(AGENT_A, 0, bytes32(0), ROOT_1, 50_000);
        guard.executePrimeCredit(c, _sign(c), 1_000e18);
        // Debt 1_000e18 → locked collateral = 1_000·10^4 / 5·10^4 = 200e18.
        assertEq(vault.withdrawableCollateral(AGENT_A), COLLATERAL - 200e18);
        vm.prank(AGENT_A);
        vm.expectRevert(
            abi.encodeWithSelector(
                PrimeCreditVault.CollateralLock.selector, COLLATERAL - 200e18
            )
        );
        vault.withdrawCollateral(COLLATERAL - 199e18);
        vm.prank(AGENT_A);
        vault.withdrawCollateral(COLLATERAL - 200e18); // exactly the lock edge
        assertEq(token.balanceOf(AGENT_A), 800e18 + 1_000e18);
    }

    // ------------------------------------------------------------------
    // Default: the parameterized first-loss waterfall + self-freeze
    // ------------------------------------------------------------------

    function test_default_waterfall_junior_absorbs_first_then_self_freeze() public {
        ActionCertificate memory c = _creditCert(AGENT_A, 0, bytes32(0), ROOT_1, 50_000);
        c.maturity = uint64(block.timestamp + 7 days); // 7-day line for the default tests
        uint256 draw = 5_000e18; // the hard 5x ceiling
        guard.executePrimeCredit(c, _sign(c), draw);
        uint256 fee = (draw * 6) / 10_000;
        vm.warp(block.timestamp + 8 days);
        guard.liquidateCredit(AGENT_A);
        // Collateral 1_000e18 recovered (to seniors); the remaining
        // 4_000.3e18 shortfall is absorbed entirely by the juniors.
        assertEq(vault.debtOf(AGENT_A), 0);
        assertEq(vault.juniorAssets(), JUNIOR - (draw - COLLATERAL + fee));
        assertEq(vault.seniorAssets(), SENIOR - (draw - COLLATERAL));
        // The shortfall was attributed to the drawing signer: threshold
        // 250e18 exceeded → autonomous self-freeze.
        assertTrue(keys.frozenSigners(signer));
        assertFalse(keys.isValidUnderwriter(signer, EPOCH));
        // A frozen signer's new certificate is refused everywhere.
        ActionCertificate memory nextCert = _creditCert(AGENT_A, 1, ROOT_1, ROOT_2, 50_000);
        vm.expectRevert(
            abi.encodeWithSelector(ParametricGuard.InvalidUnderwriter.selector, signer)
        );
        guard.executePrimeCredit(nextCert, _sign(nextCert), 1);
    }

    function test_default_reaches_senior_when_juniors_are_drained() public {
        // Redeem the entire junior tranche: the next default's shortfall
        // goes straight to the seniors. (Hoist the view read — the prank
        // applies to the very next call, views included.)
        uint256 juniorShares = vault.totalJuniorShares();
        vm.prank(LP_JUNIOR);
        vault.redeemJunior(juniorShares);
        assertEq(vault.juniorAssets(), 0);
        ActionCertificate memory c = _creditCert(AGENT_A, 0, bytes32(0), ROOT_1, 50_000);
        c.maturity = uint64(block.timestamp + 7 days); // 7-day line for the default tests
        uint256 draw = 5_000e18;
        guard.executePrimeCredit(c, _sign(c), draw);
        vm.warp(block.timestamp + 8 days);
        guard.liquidateCredit(AGENT_A);
        uint256 fee = (draw * 6) / 10_000;
        assertEq(vault.juniorAssets(), 0); // nothing left to absorb
        // Senior: −draw, +recovered collateral, −the residue shortfall.
        assertEq(
            vault.seniorAssets(),
            SENIOR - (draw - COLLATERAL) - (draw - COLLATERAL + fee)
        );
    }

    function test_liquidation_before_maturity_is_refused() public {
        ActionCertificate memory c = _creditCert(AGENT_A, 0, bytes32(0), ROOT_1, 50_000);
        c.maturity = uint64(block.timestamp + 7 days); // 7-day line for the default tests
        guard.executePrimeCredit(c, _sign(c), 1_000e18);
        vm.expectRevert(); // NotMatured — the vault refuses
        guard.liquidateCredit(AGENT_A);
    }
}
