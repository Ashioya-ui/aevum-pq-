// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {ERC20} from "@openzeppelin/contracts/token/ERC20/ERC20.sol";
import {Ownable} from "@openzeppelin/contracts/access/Ownable.sol";

/// @title MockToken
/// @notice Deterministic demo/test token (18 decimals). NOT for
/// production — on Base Sepolia the deployment binds real tokens. Used by
/// `script/Deploy.s.sol` and the Foundry test suite to stand in for USDC /
/// WETH-style assets.
contract MockToken is ERC20, Ownable {
    constructor(string memory name, string memory symbol, uint256 initialSupply)
        ERC20(name, symbol)
        Ownable(msg.sender)
    {
        _mint(msg.sender, initialSupply);
    }

    /// @notice Owner-gated faucet mint (demo/test only).
    function mint(address to, uint256 amount) external onlyOwner {
        _mint(to, amount);
    }
}
