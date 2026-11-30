import Mathlib

/-!
# Brahmagupta's problem: x + y, x - y and x y + 1 all squares

Source: https://arxiv.org/abs/2611.19315, Section 2 (A. Choudhry).

The problem is to find numbers `x, y` such that `x + y`, `x - y` and `x y + 1` are all squares.
`main` states two of the paper's constructions in full:

1. (Section 2.1, equation (2.6)) for every rational `t`, the pair
   `(x, y) = (t^2 (t^8 + 4) / 4, t^6)` has `x + y`, `x - y`, `x y + 1` all squares of rationals.
2. (Section 2.2, equations (2.8)-(2.19)) for every positive integer `m` and every `n`, let
   `(u_n, v_n)` be the sequence `(u_0, v_0) = (8 m^5, 2 m)`,
   `u_{n+1} = 4 m^4 u_n + (16 m^8 - 1) v_n`, `v_{n+1} = u_n + 4 m^4 v_n`, put `r = 2 m^2`,
   `t = u + (r^2 - 1) v`, `q = 2 t v + 2 v^2` and `(x, y) = (r (q r + 2), q)`. Then `x, y` are
   integers with `0 < y < x` and `x + y`, `x - y`, `x y + 1` are all squares of integers.

Not covered: the elliptic-curve discussion (infinitely many rational parametric solutions) and
the paper's numerical examples beyond these two families.
-/

namespace OMA.S_arxiv_2611_19315

/-- The sequence `(u_n, v_n)` of solutions of `u^2 - (16 m^8 - 1) v^2 = 4 m^2`
(the paper's recurrence (2.19), started at `(8 m^5, 2 m)`). -/
def uv (m : ℤ) : ℕ → ℤ × ℤ
  | 0 => (8 * m ^ 5, 2 * m)
  | n + 1 => (4 * m ^ 4 * (uv m n).1 + (16 * m ^ 8 - 1) * (uv m n).2,
              (uv m n).1 + 4 * m ^ 4 * (uv m n).2)

theorem main :
    (∀ t : ℚ, IsSquare (t ^ 2 * (t ^ 8 + 4) / 4 + t ^ 6) ∧
      IsSquare (t ^ 2 * (t ^ 8 + 4) / 4 - t ^ 6) ∧
      IsSquare (t ^ 2 * (t ^ 8 + 4) / 4 * t ^ 6 + 1)) ∧
    (∀ m : ℤ, 0 < m → ∀ n : ℕ,
      ∀ u v r t q x y : ℤ, u = (uv m n).1 → v = (uv m n).2 → r = 2 * m ^ 2 →
        t = u + (r ^ 2 - 1) * v → q = 2 * t * v + 2 * v ^ 2 → x = r * (q * r + 2) → y = q →
        0 < y ∧ y < x ∧ IsSquare (x + y) ∧ IsSquare (x - y) ∧ IsSquare (x * y + 1)) := by
  sorry

end OMA.S_arxiv_2611_19315
