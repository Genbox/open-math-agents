import Mathlib

/-!
# A sharp polygonal Finsler-Hadwiger inequality (the triangle case n = 3)

Source: https://arxiv.org/abs/2611.32244, main theorem for n = 3

For every simple `n`-gon of area `A` with side lengths `a_1, ..., a_n` the paper proves
`sum a_i^2 >= 4 tan(pi/n) A + c_n sum_{i<j} (a_i - a_j)^2`, with `c_n = 1 - tan(pi/n)/tan(pi/(n-1))`
and the convention `c_3 = 1`, "so that the case n = 3 is exactly the Finsler-Hadwiger inequality".

This file formalizes exactly the case `n = 3`, i.e. the stated inequality
`a^2 + b^2 + c^2 >= 4 tan(pi/3) A + ((a-b)^2 + (b-c)^2 + (c-a)^2)` for every triangle in the
Euclidean plane (including degenerate ones, where `A = 0`), with side lengths given by the
Euclidean distance on `EuclideanSpace R (Fin 2)` and the area by the shoelace formula
`A = |(q-p) x (r-p)| / 2`.  The general-`n` statement and the equality/sharpness assertions are not covered.
-/

namespace OMA.S_arxiv_2611_32244

/-- Area of the triangle with vertices `p q r` (shoelace formula). -/
noncomputable def triArea (p q r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |(q 0 - p 0) * (r 1 - p 1) - (r 0 - p 0) * (q 1 - p 1)| / 2

theorem main :
    ∀ p q r : EuclideanSpace ℝ (Fin 2),
      let a := dist q r
      let b := dist r p
      let c := dist p q
      4 * Real.tan (Real.pi / 3) * triArea p q r + 1 * ((a - b) ^ 2 + (a - c) ^ 2 + (b - c) ^ 2)
        ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  sorry

end OMA.S_arxiv_2611_32244
