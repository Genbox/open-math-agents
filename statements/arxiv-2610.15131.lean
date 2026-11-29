import Mathlib

/-!
# Polynomial identities for generalized Fibonacci sequences

Source: https://arxiv.org/abs/2610.15131, Proposition 5, case 2
Authors: Joey Glampe, Aryaman Joshi, Swagat Malla, Matthew Richey, Matthew Wright.
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

This is case 2 of Proposition 5: for the recurrence with repeated root 1,
G₀ = a, G₁ = b, and Gₙ₊₂ = 2Gₙ₊₁ - Gₙ, the identity
Gₖₙ = kGₙ + (1-k)a holds. The result is stated for all integer initial
values, including the zero sequence; cases 1 and 3 are not included.
-/

namespace OMA.S_arxiv_2610_15131

def g (a b : ℤ) : ℕ → ℤ
  | 0 => a
  | 1 => b
  | n + 2 => 2 * g a b (n + 1) - g a b n

theorem main : ∀ (a b : ℤ) (k n : ℕ),
    g a b (k * n) = (k : ℤ) * g a b n + (1 - (k : ℤ)) * a := by
  sorry

end OMA.S_arxiv_2610_15131