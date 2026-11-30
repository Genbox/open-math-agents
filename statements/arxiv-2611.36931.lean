import Mathlib

/-!
# Error terms of a quadratic recurrence
Source: https://arxiv.org/abs/2611.36931, Lemma 1(a)
Author: Alex Ashburn
Formalization: AI-generated with Codex (model gpt-6), submitted by @Genbox.

This formalizes the exact geometric formula for the error terms associated
with the recurrence for the denominators. Digit representations and the
subsequent automatic-sequence results are not asserted here.
-/

namespace OMA.S_arxiv_2611_36931

def q (k : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n+2 => k * q k (n+1) + q k n

theorem main :
    ∀ (k γ : ℝ), γ^2 + k*γ = 1 → ∀ n : ℕ,
      q k (n+1)*γ - q k n = γ*(-γ)^n := by
  sorry

end OMA.S_arxiv_2611_36931