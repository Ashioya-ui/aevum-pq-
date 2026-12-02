// SPDX-License-Identifier: MIT
pragma solidity 0.8.24;

import {Script, console2 as console} from "forge-std/Script.sol";
import {GeometricSeal} from "../src/GeometricSeal.sol";

/// @title DeploySeal — deploy the GeometricSeal verifier on top of an
///        existing Veriground deployment and grant the SEALER_ROLE to the
///        live underwriter signer (the vg-proxy `GET /health` →
///        `signerAddress`).
/// @dev   Env: `DEPLOY_SEAL_SIGNER` (0x… underwriter signer address —
///        required), standard forge script env (RPC_URL, private key).
contract DeploySeal is Script {
    function run() public {
        address signer = vm.envAddress("DEPLOY_SEAL_SIGNER");
        vm.startBroadcast();
        GeometricSeal seal = new GeometricSeal();
        seal.grantRole(seal.SEALER_ROLE(), signer);
        vm.stopBroadcast();
        console.log("seal :", address(seal));
        console.log("sealer:", signer);
    }
}
