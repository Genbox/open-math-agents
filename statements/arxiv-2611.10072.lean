import Mathlib

/-!
# A double sum with quotients of binomial coefficients

Source: https://arxiv.org/abs/2611.10072, Section 2 (the case y = -1 of the alternating
double sums of Corollary 2.3, stated explicitly in the paper for n >= 1).
Title of the paper: "Double sums involving quotients of binomial coefficients".

For every integer `n ≥ 1`,
`∑_{k=0}^{n} ∑_{j=0}^{k} C(n,j) / C(n,k) * (-1)^(k+j) = (n+1)/2`.

Covered: exactly this identity, over `ℚ`. Not covered: the other identities of the paper
(parameters `y`, `c`, `d`, the identities with `C(n+1,k)` in the denominator, Legendre sums).

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_arxiv_2611_10072

theorem main : ∀ n : ℕ, 1 ≤ n →
    ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1),
      ((n.choose j : ℚ) / (n.choose k : ℚ)) * (-1) ^ (k + j) = ((n : ℚ) + 1) / 2 := by
  sorry

end OMA.S_arxiv_2611_10072
