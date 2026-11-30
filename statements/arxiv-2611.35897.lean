import Mathlib

/-!
# Nash gradient aggregation as risk budgeting: the coordinate update

Source: https://arxiv.org/abs/2611.35897, Section 4.1 (equations (17) and (18)).
Author: Jinze Zhao.

In the cyclic coordinate descent of Algorithm 3, coordinate `i` minimizes
`h(u) = (1/2) Q u^2 + r u - b log u` over `u > 0`, where `Q = Q_ii > 0`, `b = b_i > 0`
and `r = r_i` is arbitrary. With `D = sqrt (r^2 + 4 Q b)` the paper shows that the positive
root of the first-order equation `Q u^2 + r u = b` is `u = (D - r) / (2 Q)` (17), that this equals
`2 b / (D + r)` (18), and that it is the unique minimizer of `h`.

We state: (i) `Q u^2 + r u = b` holds for a positive `u` iff `u = (D - r) / (2 Q)`;
(ii) `(D - r) / (2 Q) = 2 b / (D + r)` and this number is positive; (iii) it is the minimum of `h`
over `u > 0`, attained only there.
NOT covered: the full sweep contraction (Theorem 4.2) and the portfolio/Nash correspondence.
-/

namespace OMA.S_arxiv_2611_35897

/-- The one-dimensional coordinate objective `(1/2) Q u^2 + r u - b log u`. -/
noncomputable def coordObj (Q b r u : ℝ) : ℝ := Q / 2 * u ^ 2 + r * u - b * Real.log u

theorem main : ∀ Q b r : ℝ, 0 < Q → 0 < b →
    (0 < (Real.sqrt (r ^ 2 + 4 * Q * b) - r) / (2 * Q) ∧
     (Real.sqrt (r ^ 2 + 4 * Q * b) - r) / (2 * Q) =
       2 * b / (Real.sqrt (r ^ 2 + 4 * Q * b) + r) ∧
     (∀ u : ℝ, 0 < u → (Q * u ^ 2 + r * u = b ↔
       u = (Real.sqrt (r ^ 2 + 4 * Q * b) - r) / (2 * Q))) ∧
     IsLeast {v : ℝ | ∃ u : ℝ, 0 < u ∧ v = coordObj Q b r u}
       (coordObj Q b r ((Real.sqrt (r ^ 2 + 4 * Q * b) - r) / (2 * Q))) ∧
     (∀ u : ℝ, 0 < u →
       coordObj Q b r u = coordObj Q b r ((Real.sqrt (r ^ 2 + 4 * Q * b) - r) / (2 * Q)) →
       u = (Real.sqrt (r ^ 2 + 4 * Q * b) - r) / (2 * Q))) := by
  sorry

end OMA.S_arxiv_2611_35897
