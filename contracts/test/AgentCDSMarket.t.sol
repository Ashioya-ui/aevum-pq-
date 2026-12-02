// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {VerigroundTest} from "./VerigroundTest.t.sol";
import {ActionCertificate} from "../src/IVerigroundTypes.sol";

/// @title AgentCDSMarket suite (Category 4 — Lorentz slack derivatives)
/// @notice Full collateralization of the protection seller, premium
/// escrow, the parametric `slackBps < strikeBps` breach trigger through
/// the guard's certificate oracle, monotone breach feeds (no stale or
/// replayed certificate can ever pay twice), term expiry, and fail-closed
/// tamper paths.
contract AgentCDSMarketTest is VerigroundTest {
    bytes32 internal constant ROOT_1 = bytes32(uint256(0xD01));
    bytes32 internal constant ROOT_2 = bytes32(uint256(0xD02));

    uint256 internal constant NOTIONAL = 500e18;
    uint256 internal constant PREMIUM = 5e18; // 100 bps of notional
    uint256 internal constant STRIKE = 9_900; // breach iff slack < 9900

    function setUp() public {
        _deploySystems(500_000e18);
        _fund(CDS_SELLER, NOTIONAL, address(cds));
        _fund(CDS_BUYER, PREMIUM, address(cds));
    }

    /// @notice A slack-reporting certificate: slack 9375 (below the strike
    /// 9900) signed by the underwriter.
    function _breachCert(address agent, uint64 nonce) internal pure returns (ActionCertificate memory) {
        return _cert(agent, nonce, bytes32(0), ROOT_1, 9375, 45_156, VOLUME, 0);
    }

    /// @notice A healthy certificate: slack 9999, above the strike.
    function _healthyCert(address agent, uint64 nonce) internal pure returns (ActionCertificate memory) {
        return _cert(agent, nonce, bytes32(0), ROOT_2, 9_999, 49_992, VOLUME, 0);
    }

    function _openPosition(address agent) internal returns (uint256 id) {
        vm.prank(CDS_SELLER);
        id = cds.sellProtection(agent, NOTIONAL, STRIKE, 100, 7 days); // 100 bps premium
        vm.prank(CDS_BUYER);
        cds.buyProtection(id);
    }

    function test_full_collateral_and_premium_escrowed() public {
        uint256 id = _openPosition(AGENT_A);
        assertEq(token.balanceOf(CDS_SELLER), 0);
        assertEq(token.balanceOf(CDS_BUYER), 0);
        assertEq(token.balanceOf(address(cds)), NOTIONAL + PREMIUM);
        // The position is active with the exact listed terms (the public
        // auto-getter flattens the struct into a tuple).
        (address agent, address seller, address buyer,,,,,) = cds.protections(id);
        assertEq(agent, AGENT_A);
        assertEq(seller, CDS_SELLER);
        assertEq(buyer, CDS_BUYER);
    }

    function test_breach_pays_the_buyer_from_sellers_collateral() public {
        uint256 id = _openPosition(AGENT_A);
        ActionCertificate memory c = _breachCert(AGENT_A, 0);
        // v0.2 pull-based settlement: the trigger advances the state and
        // records the claimables without pushing tokens...
        vm.prank(CDS_BUYER);
        cds.triggerBreach(id, c, _sign(c));
        assertEq(token.balanceOf(CDS_BUYER), 0);
        assertEq(cds.buyerClaim(id), NOTIONAL);
        assertEq(cds.sellerClaim(id), PREMIUM);
        // ...then each side pulls its payout.
        vm.prank(CDS_BUYER);
        cds.claimBreachPayout(id);
        vm.prank(CDS_SELLER);
        cds.claimSellerPayout(id);
        assertEq(token.balanceOf(CDS_BUYER), NOTIONAL);
        assertEq(token.balanceOf(CDS_SELLER), PREMIUM); // seller keeps the premium
        assertEq(token.balanceOf(address(cds)), 0);
    }

    function test_no_breach_when_slack_above_strike() public {
        uint256 id = _openPosition(AGENT_A);
        ActionCertificate memory c = _healthyCert(AGENT_A, 0);
        vm.prank(CDS_BUYER);
        vm.expectRevert(
            abi.encodeWithSelector(AgentCDSMarketErrors.NoBreach.selector, id, 9_999, STRIKE)
        );
        cds.triggerBreach(id, c, _sign(c));
    }

    function test_certificate_must_match_the_protected_agent() public {
        uint256 id = _openPosition(AGENT_A);
        ActionCertificate memory c = _breachCert(AGENT_B, 0); // wrong agent
        vm.prank(CDS_BUYER);
        vm.expectRevert(
            abi.encodeWithSelector(AgentCDSMarketErrors.BreachAgentMismatch.selector, id, AGENT_B, AGENT_A)
        );
        cds.triggerBreach(id, c, _sign(c));
    }

    function test_stale_certificates_cannot_pay_twice() public {
        // Two positions on the same agent, two sellers.
        _fund(CDS_SELLER, NOTIONAL, address(cds));
        vm.prank(CDS_SELLER);
        uint256 id1 = cds.sellProtection(AGENT_A, NOTIONAL, STRIKE, 100, 7 days);
        vm.prank(CDS_SELLER);
        uint256 id2 = cds.sellProtection(AGENT_A, NOTIONAL, STRIKE, 100, 7 days);
        vm.prank(CDS_BUYER);
        cds.buyProtection(id1);
        _fund(CDS_BUYER, PREMIUM, address(cds));
        vm.prank(CDS_BUYER);
        cds.buyProtection(id2);
        // The same certificate pays the first position...
        ActionCertificate memory c = _breachCert(AGENT_A, 0);
        vm.prank(CDS_BUYER);
        cds.triggerBreach(id1, c, _sign(c));
        // ...but is stale for the second (replay protection).
        vm.prank(CDS_BUYER);
        vm.expectRevert(
            abi.encodeWithSelector(AgentCDSMarketErrors.StaleCertificate.selector, id2, 0, 0)
        );
        cds.triggerBreach(id2, c, _sign(c));
        // A strictly fresher certificate (nonce 1) pays the second.
        ActionCertificate memory fresh = _breachCert(AGENT_A, 1);
        vm.prank(CDS_BUYER);
        cds.triggerBreach(id2, fresh, _sign(fresh));
        // The buyer claims both payouts.
        vm.prank(CDS_BUYER);
        cds.claimBreachPayout(id1);
        vm.prank(CDS_BUYER);
        cds.claimBreachPayout(id2);
        assertEq(token.balanceOf(CDS_BUYER), 2 * NOTIONAL);
    }

    function test_unauthorized_certificate_signer_reverts() public {
        uint256 id = _openPosition(AGENT_A);
        ActionCertificate memory c = _breachCert(AGENT_A, 0);
        uint256 roguePk = 0xBAD;
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(roguePk, _certDigest(c));
        vm.prank(CDS_BUYER);
        vm.expectRevert(); // the oracle rejects the non-underwriter signer
        cds.triggerBreach(id, c, abi.encodePacked(r, s, v));
    }

    function test_expired_term_cannot_trigger_but_settles_to_seller() public {
        uint256 id = _openPosition(AGENT_A);
        vm.warp(block.timestamp + 8 days);
        (,,,,,, uint64 expiresAt,) = cds.protections(id);
        ActionCertificate memory c = _breachCert(AGENT_A, 0);
        vm.prank(CDS_BUYER);
        vm.expectRevert(
            abi.encodeWithSelector(AgentCDSMarketErrors.TermOver.selector, id, expiresAt)
        );
        cds.triggerBreach(id, c, _sign(c));
        // Term over, no breach: the seller reclaims collateral + premium
        // (pull-based — settleExpiry records the claimable).
        vm.prank(CDS_SELLER);
        cds.settleExpiry(id);
        vm.prank(CDS_SELLER);
        cds.claimSellerPayout(id);
        assertEq(token.balanceOf(CDS_SELLER), NOTIONAL + PREMIUM);
    }

    function test_open_protection_is_not_yet_active() public {
        vm.prank(CDS_SELLER);
        uint256 id = cds.sellProtection(AGENT_A, NOTIONAL, STRIKE, 100, 7 days);
        ActionCertificate memory c = _breachCert(AGENT_A, 0);
        vm.prank(CDS_BUYER);
        vm.expectRevert(); // NotActive — nobody bought it yet
        cds.triggerBreach(id, c, _sign(c));
    }

    function test_unknown_protection_reverts() public {
        vm.expectRevert(
            abi.encodeWithSelector(AgentCDSMarketErrors.UnknownProtection.selector, 0)
        );
        cds.getProtection(0);
    }
}

/// @notice Error selectors of AgentCDSMarket for expectRevert encodings.
interface AgentCDSMarketErrors {
    error NoBreach(uint256 id, int64 slackBps, uint256 strikeBps);
    error BreachAgentMismatch(uint256 id, address got, address want);
    error StaleCertificate(uint256 id, uint256 have, uint256 used);
    error TermOver(uint256 id, uint64 expiresAt);
    error UnknownProtection(uint256 id);
}
