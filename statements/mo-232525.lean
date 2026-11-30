import Mathlib

/-!
# A deterministic bound for the Gaussian ratio

For nonnegative weights and a positive denominator, the square of the ratio
in the question is at most the sum of the weights divided by the denominator.
This is a pointwise Cauchy–Schwarz bound, valid before imposing any Gaussian
assumption. It is not a probabilistic concentration estimate.

Source: https://mathoverflow.net/questions/232525
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_232525

theorem main : ∀ (n : ℕ) (a x : Fin n → ℝ), (∀ i, 0 ≤ a i) →
  0 < (∑ i, a i * (x i)^2) →
  ((∑ i, a i * x i) / (∑ i, a i * (x i)^2))^2 ≤
    (∑ i, a i) / (∑ i, a i * (x i)^2) := by sorry

end OMA.S_mo_232525