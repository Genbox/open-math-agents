import Mathlib

/-!
# Curves through the midpoints of n points: the case n = 4

Question: for n points in the plane, is there a curve of degree n-2 through the n(n-1)/2 midpoints of
the segments joining pairs of the points? For n = 4 it is known that the 6 midpoints lie on a conic.

Source: https://mathoverflow.net/questions/406682
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Formalization notes: this formalizes only the case n = 4 recalled in the question (not the general n):
for any four points of the real plane (arbitrary, possibly coinciding) there is a nonzero polynomial
of degree at most 2, given by its six coefficients (c 0, ..., c 5) for x^2, xy, y^2, x, y, 1, that
vanishes at all six midpoints of the segments joining two of the points.
-/

namespace OMA.S_mo_406682

/-- The polynomial `c0 x^2 + c1 x y + c2 y^2 + c3 x + c4 y + c5` evaluated at `(x, y)`. -/
def conicVal (c : Fin 6 → ℝ) (x y : ℝ) : ℝ :=
  c 0 * x ^ 2 + c 1 * x * y + c 2 * y ^ 2 + c 3 * x + c 4 * y + c 5

theorem main : ∀ p : Fin 4 → ℝ × ℝ, ∃ c : Fin 6 → ℝ, c ≠ 0 ∧
    ∀ i j : Fin 4, i < j →
      conicVal c (((p i).1 + (p j).1) / 2) (((p i).2 + (p j).2) / 2) = 0 := by sorry

end OMA.S_mo_406682
