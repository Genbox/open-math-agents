import Mathlib

/-!
# Divisor sums of powers of two

The question states that the Mersenne number 2ⁿ⁻¹ equals the sum of divisors
of 2ⁿ⁻¹. In the equivalent indexing n = m + 1 and with subtraction avoided,
we verify that the divisor sum of 2ᵐ plus one equals 2ᵐ⁺¹.

Source: https://mathoverflow.net/questions/425552
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_425552

theorem main : ∀ m : ℕ, ArithmeticFunction.sigma 1 (2^m) + 1 = 2^(m+1) := by sorry

end OMA.S_mo_425552