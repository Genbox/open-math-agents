import Mathlib

/-!
# Inverse-square equilibrium of an arithmetic progression
Source: https://arxiv.org/abs/2610.06944, converse of Theorem 1.2
Author: Alper Ferudun
Formalization: AI-generated with Codex (model gpt-6), submitted by @Genbox.

For a positive step and an arbitrary origin, this formalizes the convergence
and equality of the two inverse-square force sums at every point. It does not
formalize the converse classification of all equilibria.
-/

namespace OMA.S_arxiv_2610_06944

def point (a b : ℝ) (i : ℤ) : ℝ := a * i + b

theorem main :
    ∀ (a b : ℝ), 0 < a → ∀ i : ℤ,
      Summable (fun k : ℕ => (point a b i - point a b (i - (k+1)))⁻¹ ^ 2) ∧
      Summable (fun k : ℕ => (point a b (i + (k+1)) - point a b i)⁻¹ ^ 2) ∧
      (∑' k : ℕ, (point a b i - point a b (i - (k+1)))⁻¹ ^ 2) =
      (∑' k : ℕ, (point a b (i + (k+1)) - point a b i)⁻¹ ^ 2) := by
  sorry

end OMA.S_arxiv_2610_06944