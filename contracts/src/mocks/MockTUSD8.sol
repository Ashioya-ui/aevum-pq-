// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {ERC20} from "@openzeppelin/contracts/token/ERC20/ERC20.sol";
import {Ownable} from "@openzeppelin/contracts/access/Ownable.sol";

/// @title MockTUSD8
/// @notice Deterministic 8-decimal test token standing in for the
/// official Aevum `tUSD8`
/// (`0x456569838f1d43009A91ebA4263147Afd7233483`, a FiatToken clone
/// with 8 decimals). Local-Anvil only — the Aevum deployment binds the
/// real token (the deploy script asserts `decimals() == 8`).
contract MockTUSD8 is ERC20, Ownable {
    constructor(string memory name, string memory symbol, uint256 initialSupply)
        ERC20(name, symbol)
        Ownable(msg.sender)
    {
        _mint(msg.sender, initialSupply);
    }

    /// @notice tUSD8 uses 8 decimals (raw units: `0.05 tUSD8` = 5e6).
    function decimals() public pure override returns (uint8) {
        return 8;
    }

    /// @notice Owner-gated faucet mint (demo/test only).
    function mint(address to, uint256 amount) external onlyOwner {
        _mint(to, amount);
    }
}
