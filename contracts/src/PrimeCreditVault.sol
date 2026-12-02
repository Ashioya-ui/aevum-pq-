// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {SafeERC20} from "@openzeppelin/contracts/token/ERC20/utils/SafeERC20.sol";
import {ReentrancyGuard} from "@openzeppelin/contracts/utils/ReentrancyGuard.sol";
import {IERC20} from "@openzeppelin/contracts/token/ERC20/IERC20.sol";
import {IParametricGuard} from "./IVerigroundTypes.sol";

/// @title PrimeCreditVault
/// @notice VERIGROUND DeFi v0.2 — the two-tier prime brokerage vault
/// (Category 1): a **senior** USDC-style LP tranche funding the
/// undercollateralized credit lines, and a **junior** first-loss tranche
/// that earns every underwriting fee and absorbs defaults before the
/// seniors lose anything (the parameterized waterfall).
///
/// Credit execution is exclusively driven by `ParametricGuard`
/// (`executePrimeCredit`), which verifies the kernel's EIP-712
/// certificates and enforces the `maxLeverageBps` bound (≤ 5.0x) and the
/// TVL risk caps. This vault holds the accounting discipline:
///
///  - `executeCreditLine` funds a draw from the senior tranche; the
///    certificate's `feeBps` accrues to the agent's debt as the junior
///    tranche's future income;
///  - `repay` applies payments fee-first (fee → junior tranche), then
///    principal (→ senior tranche);
///  - `absorbDefault` (overdue only) runs the first-loss waterfall:
///    remaining agent collateral → senior tranche recovery, then the
///    **junior tranche absorbs first** up to `juniorAssets`, and only the
///    residue hits the senior tranche.
///
/// Shares are pro-rata claims on their tranche (`assets × shares /
/// totalShares`), so a senior loss reduces senior redemptions and a
/// junior loss reduces junior redemptions — exactly the waterfall.
///
/// v0.2 mainnet-token hardening:
///  - **Fee-on-transfer / rebasing safety.** Every inbound transfer is
///    credited by the *measured* balance delta (before/after), never by
///    the nominal amount — a fee-on-transfer token can no longer put the
///    accounting above the real balance and lock redemptions.
///  - **Accounting TVL.** `tvl()` reports `seniorAssets + juniorAssets +
///    totalCollateral`, not `balanceOf`: direct donations can no longer
///    inflate the risk-cap base.
///  - **Reentrancy guard** on every state-mutating entry point
///    (ERC-777/1363 hook defense in depth).
///  - `setGuard` refuses the zero address.
contract PrimeCreditVault is ReentrancyGuard {
    using SafeERC20 for IERC20;

    /// @notice The settlement token of both tranches (e.g. USDC).
    IERC20 public immutable token;
    /// @notice The sole credit executor (set once after deployment).
    IParametricGuard public guard;
    /// @notice Deployer admin — may set the guard exactly once.
    address public admin;

    /// @notice The hard leverage ceiling mirror (5.0x) — the guard checks
    /// the certificate's dynamic cap, this is the second line.
    uint256 public constant LEVERAGE_CEILING_BPS = 50_000;

    // ---- senior tranche (funds the credit lines) ----
    uint256 public seniorAssets;
    uint256 public totalSeniorShares;
    mapping(address => uint256) public seniorSharesOf;

    // ---- junior tranche (first-loss, earns the underwriting fees) ----
    uint256 public juniorAssets;
    uint256 public totalJuniorShares;
    mapping(address => uint256) public juniorSharesOf;

    // ---- per-agent credit lines ----
    /// @notice Agent collateral (token units).
    mapping(address => uint256) public collateral;
    /// @notice Total agent collateral backing the accounting TVL.
    uint256 public totalCollateral;
    /// @notice Outstanding principal per agent (senior-funded).
    mapping(address => uint256) public debtPrincipal;
    /// @notice Accrued underwriting fee per agent (junior income).
    mapping(address => uint256) public debtFee;
    /// @notice Maturity of the agent's outstanding draw (unix seconds).
    mapping(address => uint256) public dueAt;

    event SeniorDeposited(address indexed lp, uint256 amount, uint256 shares);
    event SeniorRedeemed(address indexed lp, uint256 shares, uint256 amount);
    event JuniorDeposited(address indexed lp, uint256 amount, uint256 shares);
    event JuniorRedeemed(address indexed lp, uint256 shares, uint256 amount);
    event CollateralDeposited(address indexed agent, uint256 amount);
    event CollateralWithdrawn(address indexed agent, uint256 amount);
    event CreditLineDrawn(
        address indexed agent, uint256 principal, uint256 fee, uint64 maturity
    );
    event Repaid(address indexed agent, address indexed payer, uint256 amount, uint256 feePart);
    event DefaultAbsorbed(
        address indexed agent, uint256 recovered, uint256 juniorHit, uint256 seniorHit
    );

    error NotGuard(address caller);
    error GuardAlreadySet();
    error NotAdmin(address caller);
    error ZeroAmount();
    error ZeroAddress();
    error OutstandingDebt(uint256 outstanding, uint256 dueAt);
    error InsufficientSeniorLiquidity(uint256 requested, uint256 available);
    error InsufficientShares(uint256 requested, uint256 available);
    error LeverageCeiling(uint256 maxDebt, uint256 requested);
    error CollateralLock(uint256 available);
    error NotMatured(uint256 dueAt);

    modifier onlyGuard() {
        if (msg.sender != address(guard)) revert NotGuard(msg.sender);
        _;
    }

    constructor(IERC20 _token) {
        token = _token;
        admin = msg.sender;
    }

    /// @notice Wire the ParametricGuard as the sole executor (once).
    /// The zero address is refused (it would brick credit execution
    /// forever).
    function setGuard(IParametricGuard _guard) external {
        if (msg.sender != admin) revert NotAdmin(msg.sender);
        if (address(guard) != address(0)) revert GuardAlreadySet();
        if (address(_guard) == address(0)) revert ZeroAddress();
        guard = _guard;
    }

    // ------------------------------------------------------------------
    // Inbound transfers (fee-on-transfer-safe: credit the measured delta)
    // ------------------------------------------------------------------

    /// @dev Pull `amount` from `from` and return the tokens actually
    ///      received (the delta of this vault's balance) — a
    ///      fee-on-transfer or deflationary token cannot drift the
    ///      accounting above the real balance.
    function _pull(address from, uint256 amount) internal returns (uint256 received) {
        uint256 before = token.balanceOf(address(this));
        token.safeTransferFrom(from, address(this), amount);
        uint256 balanceAfter = token.balanceOf(address(this));
        require(balanceAfter >= before, "PCT: balance went backwards");
        return balanceAfter - before;
    }

    // ------------------------------------------------------------------
    // Tranches
    // ------------------------------------------------------------------

    /// @notice Deposit into the senior tranche (funds credit lines).
    /// Credits the received (post-fee) amount of fee-on-transfer tokens.
    function depositSenior(uint256 amount) external nonReentrant {
        if (amount == 0) revert ZeroAmount();
        uint256 received = _pull(msg.sender, amount);
        if (received == 0) revert ZeroAmount();
        uint256 shares = totalSeniorShares == 0
            ? received
            : (received * totalSeniorShares) / seniorAssets;
        if (shares == 0) revert ZeroAmount();
        seniorSharesOf[msg.sender] += shares;
        totalSeniorShares += shares;
        seniorAssets += received;
        emit SeniorDeposited(msg.sender, received, shares);
    }

    /// @notice Redeem senior shares pro-rata against the senior tranche.
    function redeemSenior(uint256 shares) external nonReentrant {
        if (shares == 0 || shares > seniorSharesOf[msg.sender]) revert InsufficientShares(shares, seniorSharesOf[msg.sender]);
        uint256 amount = (shares * seniorAssets) / totalSeniorShares;
        seniorSharesOf[msg.sender] -= shares;
        totalSeniorShares -= shares;
        seniorAssets -= amount;
        token.safeTransfer(msg.sender, amount);
        emit SeniorRedeemed(msg.sender, shares, amount);
    }

    /// @notice Deposit into the junior (first-loss) tranche.
    function depositJunior(uint256 amount) external nonReentrant {
        if (amount == 0) revert ZeroAmount();
        uint256 received = _pull(msg.sender, amount);
        if (received == 0) revert ZeroAmount();
        uint256 shares =
            totalJuniorShares == 0 ? received : (received * totalJuniorShares) / juniorAssets;
        if (shares == 0) revert ZeroAmount();
        juniorSharesOf[msg.sender] += shares;
        totalJuniorShares += shares;
        juniorAssets += received;
        emit JuniorDeposited(msg.sender, received, shares);
    }

    /// @notice Redeem junior shares pro-rata against the junior tranche.
    function redeemJunior(uint256 shares) external nonReentrant {
        if (shares == 0 || shares > juniorSharesOf[msg.sender]) revert InsufficientShares(shares, juniorSharesOf[msg.sender]);
        uint256 amount = (shares * juniorAssets) / totalJuniorShares;
        juniorSharesOf[msg.sender] -= shares;
        totalJuniorShares -= shares;
        juniorAssets -= amount;
        token.safeTransfer(msg.sender, amount);
        emit JuniorRedeemed(msg.sender, shares, amount);
    }

    // ------------------------------------------------------------------
    // Collateral management
    // ------------------------------------------------------------------

    /// @notice Top up an agent's collateral (anyone may sponsor an agent).
    function depositCollateral(address agent, uint256 amount) external nonReentrant {
        if (amount == 0) revert ZeroAmount();
        uint256 received = _pull(msg.sender, amount);
        if (received == 0) revert ZeroAmount();
        collateral[agent] += received;
        totalCollateral += received;
        emit CollateralDeposited(agent, received);
    }

    /// @notice Withdraw own collateral, keeping the hard 5.0x leverage
    /// ceiling on outstanding debt.
    function withdrawCollateral(uint256 amount) external nonReentrant {
        uint256 available = withdrawableCollateral(msg.sender);
        if (amount > available) revert CollateralLock(available);
        collateral[msg.sender] -= amount;
        totalCollateral -= amount;
        token.safeTransfer(msg.sender, amount);
        emit CollateralWithdrawn(msg.sender, amount);
    }

    /// @notice Collateral withdrawable under the hard leverage ceiling:
    /// `collateral − debt·10^4 / 50_000`.
    function withdrawableCollateral(address agent) public view returns (uint256) {
        uint256 locked = (debtPrincipal[agent] * 10_000) / LEVERAGE_CEILING_BPS;
        return collateral[agent] > locked ? collateral[agent] - locked : 0;
    }

    /// @notice Agent collateral (guard's leverage bound input).
    function collateralOf(address agent) external view returns (uint256) {
        return collateral[agent];
    }

    /// @notice The vault's total value locked — the **accounting** TVL
    /// (`seniorAssets + juniorAssets + totalCollateral`). v0.2: never
    /// `balanceOf`, so direct token donations cannot inflate the risk-cap
    /// base used by the guard's payout caps.
    function tvl() external view returns (uint256) {
        return seniorAssets + juniorAssets + totalCollateral;
    }

    // ------------------------------------------------------------------
    // Credit lines (guard-only)
    // ------------------------------------------------------------------

    /// @notice Fund an undercollateralized draw: senior tranche out,
    /// principal + fee recorded as the agent's debt (the fee is the junior
    /// tranche's income). The guard has already verified the certificate,
    /// its `maxLeverageBps` bound, the signed volume/maturity and the TVL
    /// caps, and that the agent has no outstanding line.
    function executeCreditLine(
        address agent,
        uint256 principal,
        uint256 fee,
        uint64 maturity
    ) external onlyGuard nonReentrant {
        if (principal == 0) revert ZeroAmount();
        if (seniorAssets < principal) {
            revert InsufficientSeniorLiquidity(principal, seniorAssets);
        }
        // Hard 5.0x ceiling on the total debt (defense in depth).
        uint256 maxDebt = (collateral[agent] * LEVERAGE_CEILING_BPS) / 10_000;
        if (debtPrincipal[agent] + principal > maxDebt) {
            revert LeverageCeiling(maxDebt, debtPrincipal[agent] + principal);
        }
        // v0.2: one line per agent — the maturity of an outstanding line
        // can never be silently overwritten.
        if (debtPrincipal[agent] != 0 || debtFee[agent] != 0 || dueAt[agent] != 0) {
            revert OutstandingDebt(debtPrincipal[agent] + debtFee[agent], dueAt[agent]);
        }
        seniorAssets -= principal;
        debtPrincipal[agent] += principal;
        debtFee[agent] += fee;
        dueAt[agent] = maturity;
        token.safeTransfer(agent, principal);
        emit CreditLineDrawn(agent, principal, fee, maturity);
    }

    /// @notice Repay an agent's debt (fee-first waterfall: the fee part
    /// becomes junior income, the principal part returns to the seniors).
    /// Anyone may repay on the agent's behalf. Credits the tokens actually
    /// received (fee-on-transfer safe).
    function repay(address agent, uint256 amount) external nonReentrant {
        if (amount == 0) revert ZeroAmount();
        uint256 received = _pull(msg.sender, amount);
        if (received == 0) revert ZeroAmount();
        uint256 feePart = received < debtFee[agent] ? received : debtFee[agent];
        debtFee[agent] -= feePart;
        juniorAssets += feePart;
        uint256 rest = received - feePart;
        uint256 principalPart = rest < debtPrincipal[agent] ? rest : debtPrincipal[agent];
        debtPrincipal[agent] -= principalPart;
        seniorAssets += principalPart;
        if (debtPrincipal[agent] == 0 && debtFee[agent] == 0) {
            // The line is fully repaid — the agent may draw again.
            dueAt[agent] = 0;
        }
        emit Repaid(agent, msg.sender, received, feePart);
    }

    /// @notice Absorb a matured default: the parameterized first-loss
    /// waterfall. Returns `(shortfall, juniorHit)`; the shortfall is the
    /// total loss absorbed by the tranches (recovered collateral first,
    /// then the junior tranche, then the senior tranche). Guard-only.
    function absorbDefault(
        address agent
    ) external onlyGuard nonReentrant returns (uint256 shortfall, uint256 juniorHit) {
        if (block.timestamp <= dueAt[agent] || (debtPrincipal[agent] + debtFee[agent]) == 0) {
            revert NotMatured(dueAt[agent]);
        }
        uint256 outstanding = debtPrincipal[agent] + debtFee[agent];
        // 1. Recover the agent's remaining collateral (senior tranche
        //    receives recoveries first).
        uint256 recovered = collateral[agent] < outstanding ? collateral[agent] : outstanding;
        collateral[agent] -= recovered;
        totalCollateral -= recovered;
        seniorAssets += recovered;
        // 2. The junior tranche absorbs first, up to its full size.
        uint256 remaining = outstanding - recovered;
        juniorHit = juniorAssets < remaining ? juniorAssets : remaining;
        juniorAssets -= juniorHit;
        remaining -= juniorHit;
        // 3. The residue hits the senior tranche.
        uint256 seniorHit = remaining;
        if (seniorHit > seniorAssets) {
            seniorHit = seniorAssets; // accounting floor — never over-draw
        }
        seniorAssets -= seniorHit;
        debtPrincipal[agent] = 0;
        debtFee[agent] = 0;
        dueAt[agent] = 0;
        shortfall = juniorHit + seniorHit;
        emit DefaultAbsorbed(agent, recovered, juniorHit, seniorHit);
    }

    /// @notice Outstanding debt of an agent (principal + accrued fee).
    function debtOf(address agent) external view returns (uint256) {
        return debtPrincipal[agent] + debtFee[agent];
    }
}
