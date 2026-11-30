import Mathlib

/-!
# On the Bayesian analysis of a non-identifiable binomial model

Source: https://arxiv.org/abs/2611.36382, Lemma 2.1
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Model: `Y | p₁, p₂ ~ Binomial(n, p₁ p₂)` with `(p₁, p₂)` uniform on the unit square. The product
`W = p₁ p₂` has density `-ln w` on `(0, 1)` (this standard fact is taken as the starting
point, as in the paper's proof), so the marginal pmf is
`p(y) = ∫₀¹ C(n, y) w^y (1 - w)^(n - y) (-ln w) dw`, `y = 0, …, n`.

Lemma 2.1 (the "harmonic number distribution"): with `H_m` the `m`-th harmonic number,
`p(y) = (H_{n+1} - H_y) / (n + 1)`, and the cdf is
`P(Y ≤ y) = ((y + 1) / (n + 1)) (H_{n+1} - H_{y+1} + 1)`.

Covered: both formulas, for every `n` and every `y ≤ n`, with `p(y)` defined by the integral
against the density `-ln w` (the change of variables from the unit square to `W` is not
formalized).
-/

namespace OMA.S_arxiv_2611_36382

/-- Marginal pmf of `Y`: binomial pmf integrated against the density `-ln w` of `W = p₁ p₂`. -/
noncomputable def pmf (n y : ℕ) : ℝ :=
  ∫ w in (0 : ℝ)..1, (n.choose y : ℝ) * w ^ y * (1 - w) ^ (n - y) * (-Real.log w)

/-- Lemma 2.1 of arXiv:2611.36382: pmf and cdf of `Y` in terms of harmonic numbers. -/
theorem main : ∀ n y : ℕ, y ≤ n →
    pmf n y = ((harmonic (n + 1) : ℝ) - harmonic y) / (n + 1) ∧
    ∑ k ∈ Finset.range (y + 1), pmf n k =
      ((y : ℝ) + 1) / (n + 1) * ((harmonic (n + 1) : ℝ) - harmonic (y + 1) + 1) := by
  sorry

end OMA.S_arxiv_2611_36382
