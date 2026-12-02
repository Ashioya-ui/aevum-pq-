// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {SafeERC20} from "@openzeppelin/contracts/token/ERC20/utils/SafeERC20.sol";
import {ReentrancyGuard} from "@openzeppelin/contracts/utils/ReentrancyGuard.sol";
import {IERC20} from "@openzeppelin/contracts/token/ERC20/IERC20.sol";
import {
    ActionCertificate,
    IParametricGuard
} from "./IVerigroundTypes.sol";

/// @title AgentCDSMarket
/// @notice VERIGROUND DeFi v0.2 — Category 4: **fully collateralized**
/// agent-CDS on the Lorentz slack parameter.
///
/// A protection seller posts the **entire notional** as collateral and
/// lists protection on an autonomous agent at a parametric strike:
/// `slackBps < strikeBps` is the breach event. A protection buyer pays an
/// upfront premium (escrowed). If a valid underwriter certificate reports
/// the agent's normalized remaining slack strictly below the strike within
/// the term (verified through the ParametricGuard oracle), the buyer is
/// paid the full notional from the seller's collateral — no partial
/// settlements, no counterparty risk. If the term expires without a
/// breach, the seller reclaims the collateral plus the premium.
///
/// Breach feeds are monotone per agent: every certificate has a replay
/// nonce, and `triggerBreach` requires a strictly fresher certificate
/// nonce than any previously used breach report for that agent — a stale
/// (or replayed) low-slack certificate can never pay out twice.
///
/// v0.2 hardening: payouts are **pull-based**. `triggerBreach` /
/// `settleExpiry` advance the state machine and record claimable
/// balances; the buyer claims with `claimBreachPayout` and the seller
/// with `claimSellerPayout`. A blacklisted (USDC-style) or reverting
/// payee can no longer brick the settlement — the claim simply waits
/// until the account can receive again. All entry points are
/// reentrancy-guarded.
contract AgentCDSMarket is ReentrancyGuard {
    using SafeERC20 for IERC20;

    /// @notice Protection lifecycle.
    enum State {
        Open, /// @dev listed, unmatched
        Active, /// @dev buyer matched, premium escrowed
        Paid, /// @dev breach settled — buyer payout claimable
        Expired, /// @dev term over, no breach — seller payout claimable
        Settled /// @dev every payout claimed — position closed
    }

    /// @notice One listed protection position.
    struct Protection {
        address agent; /// @dev the protected autonomous agent
        address seller; /// @dev posted the full notional collateral
        address buyer; /// @dev paid the premium
        uint256 notional; /// @dev payout on breach (seller's collateral)
        uint256 strikeBps; /// @dev breach iff certified slackBps < strike
        uint256 premium; /// @dev upfront premium (escrowed until exit)
        uint64 expiresAt; /// @dev term end (unix seconds)
        State state;
    }

    /// @notice The settlement + collateral token.
    IERC20 public immutable token;
    /// @notice The underwriter certificate oracle (ParametricGuard).
    IParametricGuard public immutable guard;

    /// @notice All protection positions (`protections(id)`).
    Protection[] public protections;
    /// @notice The highest certificate nonce used in a breach report for an
    /// agent, stored **incremented** (`cert.nonce + 1`; 0 = never used) —
    /// monotone breach feeds with a clean sentinel.
    mapping(address => uint256) public lastBreachNonce;
    /// @notice v0.2 pull-based payouts: the buyer's claimable amount on a
    /// breach (per protection id).
    mapping(uint256 => uint256) public buyerClaim;
    /// @notice v0.2 pull-based payouts: the seller's claimable amount
    /// (premium on breach; notional + premium on expiry).
    mapping(uint256 => uint256) public sellerClaim;

    event ProtectionSold(
        uint256 indexed id,
        address indexed agent,
        address indexed seller,
        uint256 notional,
        uint256 strikeBps,
        uint256 premium,
        uint64 expiresAt
    );
    event ProtectionBought(uint256 indexed id, address indexed buyer);
    event BreachPaid(
        uint256 indexed id, address indexed buyer, uint256 notional, int64 slackBps, address signer
    );
    event ProtectionExpired(uint256 indexed id, address indexed seller, uint256 returned);
    event BreachPayoutClaimed(uint256 indexed id, address indexed buyer, uint256 amount);
    event SellerPayoutClaimed(uint256 indexed id, address indexed seller, uint256 amount);

    error UnknownProtection(uint256 id);
    error NotOpen(uint256 id, State state);
    error NotActive(uint256 id, State state);
    error NothingClaimable(uint256 id);
    error TermOver(uint256 id, uint64 expiresAt);
    error TermNotOver(uint256 id, uint64 expiresAt);
    error BreachAgentMismatch(uint256 id, address got, address want);
    error StaleCertificate(uint256 id, uint256 have, uint256 used);
    error NoBreach(uint256 id, int64 slackBps, uint256 strikeBps);
    error InvalidStrike(uint256 strikeBps);
    error ZeroAmount();

    constructor(IERC20 _token, IParametricGuard _guard) {
        token = _token;
        guard = _guard;
    }

    /// @notice List protection: post the **full notional** as collateral.
    /// `premiumBps` is the upfront premium in bps of the notional.
    function sellProtection(
        address agent,
        uint256 notional,
        uint256 strikeBps,
        uint256 premiumBps,
        uint64 termSeconds
    ) external returns (uint256 id) {
        if (notional == 0) revert ZeroAmount();
        if (strikeBps == 0 || strikeBps > 10_000) revert InvalidStrike(strikeBps);
        uint256 premium = (notional * premiumBps) / 10_000;
        token.safeTransferFrom(msg.sender, address(this), notional); // full collateralization
        id = protections.length;
        protections.push(
            Protection({
                agent: agent,
                seller: msg.sender,
                buyer: address(0),
                notional: notional,
                strikeBps: strikeBps,
                premium: premium,
                expiresAt: uint64(block.timestamp + termSeconds),
                state: State.Open
            })
        );
        emit ProtectionSold(id, agent, msg.sender, notional, strikeBps, premium, uint64(block.timestamp + termSeconds));
    }

    /// @notice Buy a listed protection: pay the upfront premium (escrowed
    /// until breach payout or expiry).
    function buyProtection(uint256 id) external nonReentrant {
        Protection storage p = _protection(id);
        if (p.state != State.Open) revert NotOpen(id, p.state);
        if (block.timestamp > p.expiresAt) revert TermOver(id, p.expiresAt);
        token.safeTransferFrom(msg.sender, address(this), p.premium);
        p.buyer = msg.sender;
        p.state = State.Active;
        emit ProtectionBought(id, msg.sender);
    }

    /// @notice Settle a breach: `cert` must be a valid underwriter
    /// certificate for exactly the protected agent (verified through the
    /// ParametricGuard oracle), strictly fresher than any previously used
    /// breach feed for that agent, reporting `slackBps < strikeBps`. The
    /// buyer's full notional and the seller's premium become claimable
    /// (pull-based — a blacklisted payee cannot brick the settlement).
    function triggerBreach(
        uint256 id,
        ActionCertificate calldata cert,
        bytes calldata signature
    ) external nonReentrant {
        Protection storage p = _protection(id);
        if (p.state != State.Active) revert NotActive(id, p.state);
        if (block.timestamp > p.expiresAt) revert TermOver(id, p.expiresAt);
        // The certificate oracle: valid underwriter signature + epoch +
        // deadline (reverts on anything malformed — fail-closed).
        (address signer, ) = guard.verifyCertificate(cert, signature);
        if (cert.agentId != p.agent) {
            revert BreachAgentMismatch(id, cert.agentId, p.agent);
        }
        // Monotone breach feed: stored slot is `cert.nonce + 1`, so a
        // fresh nonce-0 certificate passes (0 = slot unused) while any
        // replay or stale regression is refused.
        uint256 slot = uint256(cert.nonce) + 1;
        if (slot <= lastBreachNonce[p.agent]) {
            uint256 used = lastBreachNonce[p.agent] == 0 ? 0 : lastBreachNonce[p.agent] - 1;
            revert StaleCertificate(id, cert.nonce, used);
        }
        if (cert.slackBps >= int64(uint64(p.strikeBps))) {
            revert NoBreach(id, cert.slackBps, p.strikeBps);
        }
        lastBreachNonce[p.agent] = slot;
        p.state = State.Paid;
        buyerClaim[id] = p.notional;
        sellerClaim[id] = p.premium;
        emit BreachPaid(id, p.buyer, p.notional, cert.slackBps, signer);
    }

    /// @notice Settle an unbreached, expired protection: the seller's
    /// full collateral plus the premium becomes claimable (pull-based).
    function settleExpiry(uint256 id) external nonReentrant {
        Protection storage p = _protection(id);
        if (p.state != State.Active) revert NotActive(id, p.state);
        if (block.timestamp <= p.expiresAt) revert TermNotOver(id, p.expiresAt);
        p.state = State.Expired;
        uint256 returned = p.notional + p.premium;
        sellerClaim[id] = returned;
        emit ProtectionExpired(id, p.seller, returned);
    }

    /// @notice Claim a breach payout (buyer only). Reverts while the buyer
    /// cannot receive (e.g. blacklisted) — the claim stays available and
    /// can be retried.
    function claimBreachPayout(uint256 id) external nonReentrant {
        Protection storage p = _protection(id);
        if (p.state != State.Paid) revert NotActive(id, p.state);
        if (msg.sender != p.buyer) revert NothingClaimable(id);
        uint256 amount = buyerClaim[id];
        if (amount == 0) revert NothingClaimable(id);
        buyerClaim[id] = 0;
        token.safeTransfer(p.buyer, amount);
        if (sellerClaim[id] == 0) p.state = State.Settled;
        emit BreachPayoutClaimed(id, p.buyer, amount);
    }

    /// @notice Claim the seller payout — the premium after a breach, or
    /// the notional + premium after expiry. Reverts while the seller
    /// cannot receive; the claim stays available and can be retried.
    function claimSellerPayout(uint256 id) external nonReentrant {
        Protection storage p = _protection(id);
        if (p.state != State.Paid && p.state != State.Expired) revert NotActive(id, p.state);
        if (msg.sender != p.seller) revert NothingClaimable(id);
        uint256 amount = sellerClaim[id];
        if (amount == 0) revert NothingClaimable(id);
        sellerClaim[id] = 0;
        token.safeTransfer(p.seller, amount);
        if (buyerClaim[id] == 0) p.state = State.Settled;
        emit SellerPayoutClaimed(id, p.seller, amount);
    }

    /// @notice The stored protection record (reverts on unknown ids).
    function getProtection(uint256 id) external view returns (Protection memory) {
        return _protection(id);
    }

    function _protection(uint256 id) internal view returns (Protection storage) {
        if (id >= protections.length) revert UnknownProtection(id);
        return protections[id];
    }
}
