import Mathlib

/-!
# Even part of `(x_1 + ... + x_n)^{2k}` in terms of elementary symmetric polynomials of squares

`E[p]` keeps only the monomials of `p` that are even in every variable. The question lists
`E[(x_1+...+x_n)^2] = e_1`, `E[(...)^4] = e_1^2 + 4 e_2`, `E[(...)^6] = e_1^3 + 12 e_1 e_2 + 48 e_3`,
`E[(...)^8] = e_1^4 + 24 e_1^2 e_2 + 16 e_2^2 + 256 e_1 e_3 + 1088 e_4`, where `e_j` is the `j`-th
elementary symmetric polynomial in `x_1^2, ..., x_n^2`.
Formalized here: the four listed identities in `n = 4` variables (so `e_1, ..., e_4` are all the
nonzero elementary polynomials), for integers `x_1..x_4`. `E k` is defined directly from the
multinomial expansion: the coefficient of `x^(2a)` with `|a| = k` is the multinomial coefficient
`(2k)! / ((2a_1)! ... (2a_4)!)`. The general `n` statement and the Euler number question
are not formalized.

Source: https://mathoverflow.net/questions/302490

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_302490

/-- The even part of `(x1 + x2 + x3 + x4)^(2k)`: the sum over exponents `(2a, 2b, 2c, 2d)`,
`a + b + c + d = k`, of the multinomial coefficient times the monomial. -/
def E (k : ℕ) (x1 x2 x3 x4 : ℤ) : ℤ :=
  ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1), ∑ c ∈ Finset.range (k + 1),
    if a + b + c ≤ k then
      (((2 * k).factorial / ((2 * a).factorial * (2 * b).factorial * (2 * c).factorial *
        (2 * (k - a - b - c)).factorial) : ℕ) : ℤ) *
        x1 ^ (2 * a) * x2 ^ (2 * b) * x3 ^ (2 * c) * x4 ^ (2 * (k - a - b - c))
    else 0

theorem main : ∀ x1 x2 x3 x4 : ℤ,
    let y1 := x1 ^ 2
    let y2 := x2 ^ 2
    let y3 := x3 ^ 2
    let y4 := x4 ^ 2
    let e1 := y1 + y2 + y3 + y4
    let e2 := y1 * y2 + y1 * y3 + y1 * y4 + y2 * y3 + y2 * y4 + y3 * y4
    let e3 := y1 * y2 * y3 + y1 * y2 * y4 + y1 * y3 * y4 + y2 * y3 * y4
    let e4 := y1 * y2 * y3 * y4
    E 1 x1 x2 x3 x4 = e1 ∧
    E 2 x1 x2 x3 x4 = e1 ^ 2 + 4 * e2 ∧
    E 3 x1 x2 x3 x4 = e1 ^ 3 + 12 * e1 * e2 + 48 * e3 ∧
    E 4 x1 x2 x3 x4 = e1 ^ 4 + 24 * e1 ^ 2 * e2 + 16 * e2 ^ 2 + 256 * e1 * e3 + 1088 * e4 := by
  sorry

end OMA.S_mo_302490
