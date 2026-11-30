import Mathlib

/-!
# Prime divisors of positive integers

Source: https://arxiv.org/abs/2606.20783, Theorem 1.3.

Every integer greater than one is divisible by a prime number.
-/

namespace OMA.S_arxiv_2606_20783

theorem main : ∀ n : ℤ, 1 < n → ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ n := by
  sorry

end OMA.S_arxiv_2606_20783