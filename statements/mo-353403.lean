import Mathlib

/-! # Decimal digits of the square root of two by integer square roots
For every natural n, the n-th digit after the decimal point of √2 is
`Nat.sqrt (2 * 10^(2*n)) % 10`. This gives an exact finite integer algorithm,
including for n = 2^2020; no efficiency claim or numerical digit is asserted.
Source: https://mathoverflow.net/questions/353403
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_353403

theorem main : ∀ n : ℕ,
  (⌊(10 : ℝ)^n * Real.sqrt 2⌋₊ % 10) = Nat.sqrt (2 * 10^(2*n)) % 10 := by sorry

end OMA.S_mo_353403