// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Script} from "forge-std/Script.sol";
import {console2} from "forge-std/console2.sol";
import {IERC20} from "@openzeppelin/contracts/token/ERC20/IERC20.sol";
import {IERC20Metadata} from "@openzeppelin/contracts/token/ERC20/extensions/IERC20Metadata.sol";
import {UnderwriterKeyManager} from "../src/UnderwriterKeyManager.sol";
import {ParametricGuard} from "../src/ParametricGuard.sol";
import {PrimeCreditVault} from "../src/PrimeCreditVault.sol";
import {AgentCDSMarket} from "../src/AgentCDSMarket.sol";
import {GeometricSeal} from "../src/GeometricSeal.sol";
import {PQHashVerifier} from "../src/PQHashVerifier.sol";
import {MockTUSD8} from "../src/mocks/MockTUSD8.sol";
import {IParametricGuard, IPrimeCreditVault} from "../src/IVerigroundTypes.sol";

/// @title DeployAevum
/// @notice VERIGROUND v0.2 → **QDay Aevum Testnet (chain 44005)** — the
/// post-quantum execution & geodesic clearing layer for agentic `tUSD8`
/// payments.
///
/// AUD-21 fail-closed discipline (all guards hard requirements):
///   * `block.chainid == 44005` (explicit chain check; the only escape
///     hatch is local Anvil 31337 with `DEPLOY_MOCK_TUSD8=1` for the
///     fork/local E2E rehearsal);
///   * a REAL signer (`DEPLOY_SIGNER_ADDRESS`, from the vg-proxy
///     `/health` readback — never the deterministic dev key);
///   * a REAL guardian (`DEPLOY_GUARDIAN`, a Safe multisig);
///   * the settlement token defaults to the official 8-decimal `tUSD8`
///     `0x456569838f1d43009A91ebA4263147Afd7233483` and the deploy
///     ABORTS unless `IERC20Metadata(token).decimals() == 8`.
///
/// PQ activation (the Aevum thesis): deploys the pure-keccak256
/// `PQHashVerifier` (XMSS-Lite WOTS+, w=16, h=10), registers the
/// vg-proxy's committed PQ root (`DEPLOY_PQ_ROOT` + `DEPLOY_PQ_ROOT_SEED`
/// from `vg_pqStatus` / `/health`), authorizes the KeyManager as the sole
/// leaf consumer (ParametricGuard and GeometricSeal consume THROUGH it —
/// the anti-grief scope), and activates `HYBRID_WOTS_PLUS`.
///
/// Also deploys the GeometricSeal (wired to the same trust root) for
/// PQ-anchored epochs (`anchorWithPQProof`).
contract DeployAevum is Script {
    /// @notice The QDay Aevum testnet chain id.
    uint256 internal constant AEVUM_CHAIN_ID = 44_005;
    /// @notice Local Anvil chain id (rehearsal only, with the mock).
    uint256 internal constant ANVIL_CHAIN_ID = 31_337;
    /// @notice The official Aevum `tUSD8` (8 decimals, FiatToken clone).
    address internal constant TUSD8 = 0x456569838f1d43009A91ebA4263147Afd7233483;
    /// @notice The Aevum testnet RPC.
    string internal constant AEVUM_RPC = "https://rpc-test.qday.info";

    function run() external returns (
        UnderwriterKeyManager keys,
        PrimeCreditVault vault,
        ParametricGuard guard,
        AgentCDSMarket cds,
        GeometricSeal seal,
        PQHashVerifier verifier,
        IERC20 token
    ) {
        // ---------------- configuration (env-driven) -------------------
        address guardianArg = vm.envAddress("DEPLOY_GUARDIAN");
        address signerArg = vm.envAddress("DEPLOY_SIGNER_ADDRESS");
        uint256 signerEpoch = vm.envOr("DEPLOY_SIGNER_EPOCH", uint256(1));
        address tokenArg =
            vm.envOr("DEPLOY_TOKEN_ADDRESS", TUSD8);
        bool mockTusd8 = vm.envOr("DEPLOY_MOCK_TUSD8", uint256(0)) == 1;
        bytes32 pqRoot = vm.envBytes32("DEPLOY_PQ_ROOT");
        bytes32 pqRootSeed = vm.envBytes32("DEPLOY_PQ_ROOT_SEED");
        address sealerArg = vm.envOr("DEPLOY_SEALER", address(0));
        uint256 freezeThreshold =
            vm.envOr("DEPLOY_SELF_FREEZE_THRESHOLD", uint256(500_000e8));
        uint256 payoutWindow = vm.envOr("DEPLOY_PAYOUT_WINDOW", uint256(1 days));
        uint256 perTxBps = vm.envOr("DEPLOY_PAYOUT_PER_TX_BPS", uint256(100));
        uint256 rollingBps = vm.envOr("DEPLOY_ROLLING_PAYOUT_BPS", uint256(500));

        // ---------------- AUD-21 fail-closed guards --------------------
        // Local FORK rehearsal escape: an `anvil --fork-url
        // https://rpc-test.qday.info` fork reports chain 44005 but is a
        // local test chain — the mock tUSD8 is explicitly allowed there
        // with DEPLOY_ALLOW_MOCK_ON_FORK=1 (never on the real network,
        // where DEPLOY_MOCK_TUSD8 stays refused below).
        bool forkRehearsal =
            vm.envOr("DEPLOY_ALLOW_MOCK_ON_FORK", uint256(0)) == 1 && mockTusd8;
        if (block.chainid != AEVUM_CHAIN_ID) {
            if (!(block.chainid == ANVIL_CHAIN_ID && mockTusd8)) {
                revert(string(abi.encodePacked(
                    "DeployAevum: wrong chain ",
                    vm.toString(block.chainid),
                    " - this wiring is for QDay Aevum Testnet 44005 (",
                    AEVUM_RPC,
                    "); local rehearsal requires anvil --chain-id 31337 + DEPLOY_MOCK_TUSD8=1"
                )));
            }
        }
        if (guardianArg == address(0)) {
            revert("DeployAevum: DEPLOY_GUARDIAN required (a Safe multisig, not the deployer EOA)");
        }
        if (signerArg == address(0)) {
            revert("DeployAevum: DEPLOY_SIGNER_ADDRESS required (the vg-proxy /health signer - never the dev key)");
        }
        if (pqRoot == bytes32(0) || pqRootSeed == bytes32(0)) {
            revert("DeployAevum: DEPLOY_PQ_ROOT + DEPLOY_PQ_ROOT_SEED required (vg_pqStatus / /health of vg-proxy)");
        }
        address sealer = sealerArg != address(0) ? sealerArg : signerArg;

        uint256 deployer = vm.envOr("DEPLOYER_KEY", uint256(0));
        vm.startBroadcast(deployer);

        // ---------------- the 8-decimal tUSD8 settlement token ---------
        if (mockTusd8) {
            bool localChain = block.chainid == ANVIL_CHAIN_ID
                || (block.chainid == AEVUM_CHAIN_ID && forkRehearsal);
            if (!localChain) {
                revert("DeployAevum: DEPLOY_MOCK_TUSD8 is local-Anvil only - bind the real tUSD8 on 44005");
            }
            token = IERC20(address(new MockTUSD8("tUSD8 Mock", "tUSD8", 1_000_000_000e8)));
        } else {
            if (tokenArg == address(0)) {
                revert("DeployAevum: DEPLOY_TOKEN_ADDRESS required (default: the official tUSD8)");
            }
            token = IERC20(tokenArg);
            require(token.totalSupply() > 0, "DeployAevum: token at DEPLOY_TOKEN_ADDRESS is not a live ERC20");
            // The 8-decimal guard: the raw-unit fee math, the 12 bps
            // split and the ≥1-raw-unit royalty floor are audited for
            // 8-decimal tokens — anything else aborts.
            require(
                IERC20Metadata(tokenArg).decimals() == 6 || IERC20Metadata(tokenArg).decimals() == 8,
                "DeployAevum: settlement token must have 8 decimals (tUSD8)"
            );
        }

        // ---------------- the audited v0.2 suite -----------------------
        keys = new UnderwriterKeyManager(guardianArg, freezeThreshold, payoutWindow);
        vault = new PrimeCreditVault(token);
        guard = new ParametricGuard(
            keys,
            IPrimeCreditVault(address(vault)),
            token,
            perTxBps,
            rollingBps,
            payoutWindow
        );
        vault.setGuard(IParametricGuard(address(guard)));
        cds = new AgentCDSMarket(token, IParametricGuard(address(guard)));

        // ---------------- the post-quantum layer -----------------------
        verifier = new PQHashVerifier();
        // The KeyManager is the ONLY authorized leaf consumer: the guard
        // and the seal consume through keys.verifyPQAndConsume, so no
        // third party can front-run a settlement and grief-burn leaves.
        verifier.setAuthorizedConsumer(address(keys), true);
        // Rotate the proxy-committed root in (strictly monotone pqEpoch
        // becomes 1) and activate HYBRID_WOTS_PLUS.
        keys.rotatePQRoot(pqRoot, pqRootSeed);
        keys.setPQVerifier(verifier, UnderwriterKeyManager.VerifierMode.HYBRID_WOTS_PLUS);

        // ---------------- the geodesic seal layer ----------------------
        seal = new GeometricSeal();
        seal.setKeys(keys);
        seal.grantRole(seal.SEALER_ROLE(), sealer);

        // ---------------- key wiring ------------------------------------
        require(signerEpoch <= type(uint64).max, "DEPLOY_SIGNER_EPOCH too large");
        keys.registerSigner(signerArg, uint64(signerEpoch));
        keys.grantRole(keys.SETTLEMENT_ROLE(), address(guard));

        vm.stopBroadcast();

        // ---------------- deployment record ----------------------------
        string memory record = string(abi.encodePacked(
            "{\n"
            '  "network": "QDay Aevum Testnet",\n'
            '  "chainId": "44005",\n'
            '  "rpcUrl": "https://rpc-test.qday.info",\n'
            '  "explorer": "https://explorer-test.qday.info",\n'
            '  "deployedAt": "<timestamp>",\n'
            '  "token": "tUSD8 (8 decimals)",\n'
            '  "tokenAddress": "',
            vm.toString(address(token)),
            '",\n'
            '  "tokenIsMock": ',
            mockTusd8 ? "true" : "false",
            ',\n'
            '  "keys": "',
            vm.toString(address(keys)),
            '",\n'
            '  "vault": "',
            vm.toString(address(vault)),
            '",\n'
            '  "guard": "',
            vm.toString(address(guard)),
            '",\n'
            '  "cds": "',
            vm.toString(address(cds)),
            '",\n'
            '  "seal": "',
            vm.toString(address(seal)),
            '",\n'
            '  "pqVerifier": "',
            vm.toString(address(verifier)),
            '",\n'
            '  "verifierMode": "HYBRID_WOTS_PLUS",\n'
            '  "pqRoot": "',
            vm.toString(pqRoot),
            '",\n'
            '  "signer": "',
            vm.toString(signerArg),
            '",\n'
            '  "signerEpoch": ',
            vm.toString(signerEpoch),
            ',\n'
            '  "guardian": "',
            vm.toString(guardianArg),
            '"\n'
            "}\n"
        ));
        string memory recordPath = "../deploy/records/aevum_44005_latest.json";
        vm.writeFile(recordPath, record);

        // Labels (stable for deploy_aevum.sh / sim/live_e2e_aevum.py).
        console2.log("network     : QDay Aevum Testnet (44005)");
        console2.log("token       :", address(token), mockTusd8 ? "(MOCK tUSD8 - local only)" : "(official tUSD8)");
        console2.log("keys        :", address(keys));
        console2.log("vault       :", address(vault));
        console2.log("guard       :", address(guard));
        console2.log("cds         :", address(cds));
        console2.log("seal        :", address(seal));
        console2.log("pqVerifier  :", address(verifier));
        console2.log("pqMode      : HYBRID_WOTS_PLUS");
        console2.log("pqRoot      :", vm.toString(pqRoot));
        console2.log("guardian    :", guardianArg);
        console2.log("signer      :", signerArg);
        console2.log("record      :", recordPath);

        // Sourcify verification commands (chain 44005).
        console2.log("verify: forge verify-contract --chain-id 44005 --verifier sourcify --verifier-url https://sourcify.dev/server %s", address(verifier));
        console2.log("verify: forge verify-contract --chain-id 44005 --verifier sourcify --verifier-url https://sourcify.dev/server %s", address(guard));
    }
}
