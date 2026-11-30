import Mathlib

/-!
# Constructing Discontinuous but Locally Bounded Rational Functions using Łojasiewicz Inequalities
Source: https://arxiv.org/abs/2606.01447, Example 4.4
Authors: Adam Coffman and Yifei Pan
Formalization: AI-generated with Codex (model gpt-6), submitted by @Genbox.

This gives the pointwise bound and the two axial values for the rational function in Example 4.4. It does not formalize its limiting or continuity claims.
-/

namespace OMA.S_arxiv_2606_01447

theorem main : ∀ x y z : ℝ,
    |z*x^2/(x^2+y^2)| ≤ |z| ∧
    (x ≠ 0 → z*x^2/(x^2+0^2) = z) ∧
    (y ≠ 0 → z*0^2/(0^2+y^2) = 0) := by
  sorry

end OMA.S_arxiv_2606_01447