import Mathlib

/-!
# Triangle area is not quadratic in side lengths

Source: https://arxiv.org/abs/2609.22320, Proposition.
Author: Eric L. Grinberg.

No quadratic expression in the side lengths gives the area of every triangle.
The result is proved on the subfamily of isosceles triangles with equal sides
one: their area is c * sqrt(4 - c²) / 4, for 0 < c < 2. A quadratic in all
three side lengths restricts to a quadratic in c on this subfamily.
-/

namespace OMA.S_arxiv_2609_22320

theorem main : ¬ ∃ A B C : ℝ, ∀ c : ℝ, 0 < c → c < 2 →
    A * c ^ 2 + B * c + C = c * Real.sqrt (4 - c ^ 2) / 4 := by
  sorry

end OMA.S_arxiv_2609_22320