import Lake
open Lake DSL

/-!
VERIGROUND DeFi — Layer 1 (pure `OrdField` algebraic layer).

Zero-Mathlib Lake build: Lean 4 core libraries only, no external
dependencies. The three Layer-1 modules are one library tower:

  SelfApproaching  (provided base file, unchanged)
  LorentzSieve     (provided base file, unchanged)
  LorentzUnderwriter (new: trajectory soundness)

A single `lake build` elaborates the whole tower and must report no
errors, no warnings, and no sorries.
-/

package «veriground» where
  -- No `require` blocks: zero Mathlib, zero external packages.

@[default_target]
lean_lib «SelfApproaching» where
  -- Provided base file, unchanged: OrdField, ip, halfspace calculus.
  roots := #[`SelfApproaching]

@[default_target]
lean_lib «LorentzSieve» where
  -- Provided base file, unchanged: ipLorentz, QL_Qsl, soundness.
  roots := #[`LorentzSieve]

@[default_target]
lean_lib «LorentzUnderwriter» where
  -- New Layer-1 theorem: online underwriting trajectory soundness.
  roots := #[`LorentzUnderwriter]
