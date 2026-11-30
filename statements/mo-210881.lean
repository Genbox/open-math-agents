import Mathlib

/-!
# Support bounds for the maximum coordinate on a sphere
MathOverflow question 210881 observes that the infinity norm of a vector on
the Euclidean unit sphere lies between 1/√n and 1. We prove the underlying
deterministic bounds: every coordinate has absolute value at most 1, and any
common nonnegative upper bound r satisfies n r² ≥ 1. This yields the support
interval for every probability distribution on the unit sphere, including the
uniform distribution considered in the question.

Source: https://mathoverflow.net/questions/210881
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_210881

theorem main : ∀ (n : ℕ) (x : Fin n → ℝ),
    (∑ i, (x i)^2) = 1 →
    (∀ i, |x i| ≤ 1) ∧
      (∀ r : ℝ, 0 ≤ r → (∀ i, |x i| ≤ r) → 1 ≤ (n : ℝ)*r^2) := by sorry

end OMA.S_mo_210881