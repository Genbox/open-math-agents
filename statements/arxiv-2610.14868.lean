import Mathlib

/-!
# An unbounded family satisfying a weighted constraint
Source: https://arxiv.org/abs/2610.14868, proof of Proposition 4.1
Authors: M. Japón and Javier Laguna-Ricart
Formalization: AI-generated with Codex (model gpt-6), submitted by @Genbox.

This formalizes the finitely supported vectors used in the proof of
Proposition 4.1: each is nonnegative, has weighted sum one for weights
2⁻ⁿ, and has a coordinate 2ⁿ. Their coordinates are unbounded. The
completeness, convexity and fixed-point assertions are not formalized.
-/

namespace OMA.S_arxiv_2610_14868

noncomputable def q (n : ℕ) : ℕ →₀ ℝ := Finsupp.single n ((2:ℝ)^n)

theorem main :
    (∀ n, (q n).sum (fun i a => ((2:ℝ)^i)⁻¹ * a) = 1 ∧
      q n n = (2:ℝ)^n ∧ ∀ i, 0 ≤ q n i) ∧
    (∀ R : ℝ, ∃ n, R < q n n) := by
  sorry

end OMA.S_arxiv_2610_14868