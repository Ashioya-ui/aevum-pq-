// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Script} from "forge-std/Script.sol";
import {console2} from "forge-std/console2.sol";
import {IERC20} from "@openzeppelin/contracts/token/ERC20/IERC20.sol";
import {UnderwriterKeyManager} from "../src/UnderwriterKeyManager.sol";
import {ParametricGuard} from "../src/ParametricGuard.sol";
import {PrimeCreditVault} from "../src/PrimeCreditVault.sol";
import {AgentCDSMarket} from "../src/AgentCDSMarket.sol";
import {MockToken} from "../src/mocks/MockToken.sol";
import {IParametricGuard, IPrimeCreditVault} from "../src/IVerigroundTypes.sol";

/// @title Deploy
/// @notice VERIGROUND DeFi v0.1 — deployment wiring for local Anvil AND
/// live Base Sepolia (chain id 84532 so the EIP-712 domain of the
/// underwriter certificates binds identically off-chain and on-chain).
///
/// Everything is env-driven with demo defaults (no env set = the exact
/// behavior the e2e demo `sim/e2e_clearinghouse_demo.py` expects):
///
///   DEPLOYER_KEY                 broadcast private key (0x…). Default:
///                                the unlocked broadcaster (anvil).
///   DEPLOY_TOKEN_ADDRESS         existing settlement token (live mode).
///                                Default 0x0: deploy the VGUSD demo token.
///   DEPLOY_GUARDIAN              guardian address (RBAC trust root).
///                                Default: the broadcaster.
///   DEPLOY_SIGNER_ADDRESS        the vg-proxy underwriter signer address
///                                (from `GET /health` → signerAddress).
///                                Default 0x0: the deterministic LOCAL-DEV
///                                ONLY key keccak("VERIGROUND-DEV-SIGNER").
///   DEPLOY_SIGNER_EPOCH          the epoch the signer signs under
///                                (VG_SIGNER_EPOCH). Default 1.
///   DEPLOY_SELF_FREEZE_THRESHOLD rolling shortfall payouts above this
///                                autonomously freeze a signer. Default
///                                500_000e18 (token units).
///   DEPLOY_PAYOUT_WINDOW         rolling window length, seconds
///                                (self-freeze + guard rolling cap).
///                                Default 1 day.
///   DEPLOY_PAYOUT_PER_TX_BPS     per-tx payout cap, bps of vault TVL.
///                                Default 100 (1%).
///   DEPLOY_ROLLING_PAYOUT_BPS    rolling payout cap, bps of TVL.
///                                Default 500 (5%).
///
/// Deployment order (the guard is the vault's sole executor and the CDS
/// market's oracle):
///   1. token — existing (live) or the VGUSD demo token
///   2. UnderwriterKeyManager(guardian)
///   3. PrimeCreditVault(token)
///   4. ParametricGuard(keys, vault, feeToken, caps)
///   5. vault.setGuard(guard)
///   6. AgentCDSMarket(token, guard)
///   7. key wiring: the underwriter signer is registered at its epoch; the
///      guard receives SETTLEMENT_ROLE (the liquidation self-freeze feed)
contract Deploy is Script {
    /// @notice The deterministic local-dev underwriter key of vg-proxy
    /// (`Proxy::dev_signer` — keccak("VERIGROUND-DEV-SIGNER")). NEVER use
    /// live: set DEPLOY_SIGNER_ADDRESS to the real proxy signer instead.
    uint256 internal constant DEV_SIGNER_KEY =
        uint256(keccak256(bytes("VERIGROUND-DEV-SIGNER")));

    function run() external returns (
        UnderwriterKeyManager keys,
        PrimeCreditVault vault,
        ParametricGuard guard,
        AgentCDSMarket cds,
        IERC20 token
    ) {
        // ---------------- configuration (env-driven, demo defaults) ----
        address tokenArg = vm.envOr("DEPLOY_TOKEN_ADDRESS", address(0));
        address guardianArg = vm.envOr("DEPLOY_GUARDIAN", address(0));
        address signerArg = vm.envOr("DEPLOY_SIGNER_ADDRESS", address(0));
        uint256 signerEpoch = vm.envOr("DEPLOY_SIGNER_EPOCH", uint256(1));
        uint256 freezeThreshold =
            vm.envOr("DEPLOY_SELF_FREEZE_THRESHOLD", uint256(500_000e18));
        uint256 payoutWindow = vm.envOr("DEPLOY_PAYOUT_WINDOW", uint256(1 days));
        uint256 perTxBps = vm.envOr("DEPLOY_PAYOUT_PER_TX_BPS", uint256(100));
        uint256 rollingBps = vm.envOr("DEPLOY_ROLLING_PAYOUT_BPS", uint256(500));

        bool live = tokenArg != address(0) || signerArg != address(0) || guardianArg != address(0);
        address signer = signerArg != address(0) ? signerArg : vm.addr(DEV_SIGNER_KEY);

        // ------------------------------------------------------------------
        // v0.2 mainnet fail-closed guards: this script must never wire
        // mock tokens or the deterministic dev signer into a production
        // chain. Allowed networks: local anvil (31337 / 84532 rehearsal
        // chain id) and Base Sepolia (84532). Anything else (Base
        // mainnet 8453, Ethereum 1, …) requires an explicit
        // DEPLOY_ALLOW_UNLISTED_CHAIN=1 plus a real token AND a real
        // signer address.
        // ------------------------------------------------------------------
        uint256 chainId = block.chainid;
        bool listedChain = chainId == 31337 || chainId == 84532;
        bool unlistedAllowed =
            vm.envOr("DEPLOY_ALLOW_UNLISTED_CHAIN", uint256(0)) == 1;
        if (!listedChain && !unlistedAllowed) {
            revert(string(abi.encodePacked(
                "Deploy: chain id ", vm.toString(chainId),
                " is not the rehearsal/Base-Sepolia network -- set DEPLOY_ALLOW_UNLISTED_CHAIN=1 for a deliberate mainnet deployment"
            )));
        }
        if (!listedChain) {
            if (tokenArg == address(0)) {
                revert("Deploy: mainnet deployment requires DEPLOY_TOKEN_ADDRESS (never the VGUSD mock)");
            }
            if (signerArg == address(0)) {
                revert("Deploy: mainnet deployment requires DEPLOY_SIGNER_ADDRESS (never the LOCAL-DEV key)");
            }
            if (guardianArg == address(0)) {
                revert("Deploy: mainnet deployment requires DEPLOY_GUARDIAN (a Safe multisig, not the deployer EOA)");
            }
        }

        uint256 deployer = vm.envOr("DEPLOYER_KEY", uint256(0));
        if (deployer != 0) {
            vm.startBroadcast(deployer);
        } else {
            vm.startBroadcast();
        }
        address guardian = guardianArg != address(0) ? guardianArg : msg.sender;

        // 1. The settlement token: existing (live) or fresh demo token.
        if (tokenArg != address(0)) {
            token = IERC20(tokenArg);
            require(token.totalSupply() > 0, "DEPLOY_TOKEN_ADDRESS: not an ERC20");
        } else {
            token = IERC20(
                address(new MockToken("VERIGROUND Demo Dollar", "VGUSD", 1_000_000_000e18))
            );
        }

        // 2. The underwriter trust root.
        keys = new UnderwriterKeyManager(guardian, freezeThreshold, payoutWindow);

        // 3. The two-tier prime credit vault.
        vault = new PrimeCreditVault(token);

        // 4. The settlement guard (TVL-relative payout caps).
        guard = new ParametricGuard(
            keys,
            IPrimeCreditVault(address(vault)),
            token,
            perTxBps,
            rollingBps,
            payoutWindow
        );

        // 5. The guard is the vault's sole credit executor.
        vault.setGuard(IParametricGuard(address(guard)));

        // 6. The CDS market (oracle: the guard).
        cds = new AgentCDSMarket(token, IParametricGuard(address(guard)));

        // 7. Key wiring: the underwriter signer at its epoch; the guard
        //    records shortfall payouts (autonomous self-freeze feed).
        require(signerEpoch <= type(uint64).max, "DEPLOY_SIGNER_EPOCH too large");
        keys.registerSigner(signer, uint64(signerEpoch));
        keys.grantRole(keys.SETTLEMENT_ROLE(), address(guard));

        vm.stopBroadcast();

        // ---------------- deployment record (console) -----------------
        // Labels are stable: deploy/deploy_base_sepolia.sh and
        // sim/e2e_clearinghouse_demo.py parse them.
        console2.log("mode        :", live ? "live-configured" : "demo-defaults");
        console2.log("token       :", address(token));
        console2.log("keys        :", address(keys));
        console2.log("vault       :", address(vault));
        console2.log("guard       :", address(guard));
        console2.log("cds         :", address(cds));
        console2.log("guardian    :", guardian);
        console2.log("signer epoch:", signerEpoch);
        if (signerArg != address(0)) {
            console2.log("signer      :", signer);
        } else {
            // Demo label kept for the e2e demo parser.
            console2.log("dev signer  :", signer);
        }
        if (live && signerArg == address(0)) {
            // Loud warning: the deterministic dev key in a live wiring.
            console2.log("WARNING: no DEPLOY_SIGNER_ADDRESS set - the LOCAL-DEV-ONLY key was registered. Rotate before real volume.");
        }
    }
}
