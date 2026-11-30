import Mathlib

/-!
# Discrepancy of the words `floor((2n+k)r) - floor((n+k)r) - floor(n r)`: rotation form

Source: https://arxiv.org/abs/2611.36940, Lemma 3 (first claim).
Author: Alex Ashburn.

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

For an irrational `r > 0` and an integer `k >= 1` the paper considers the word
`s_k(n) = floor((2n+k)r) - floor((n+k)r) - floor(n r)` (Kimberling's words in the OEIS).
Lemma 3 shows that, with `alpha = {k r}` (fractional part), `c1 = (1-alpha)/2`, `c2 = 1-alpha`,
`c3 = 1 - alpha/2`, one has for every `n >= 1` that `s_k(n)` takes only the values `0` and `1`, and
`s_k(n) = 1` exactly when `{n r}` lies in `[c1, c2) union [c3, 1)`.

Covered: this first (pointwise) claim of Lemma 3, for all irrational `r > 0`, `k >= 1`, `n >= 1`.
Not covered: the discrepancy identity (2) of the lemma, and the rest of the paper (the exact
suprema for `r = sqrt 2`).
-/

namespace OMA.S_arxiv_2611_36940

/-- The word `s_k(n) = floor((2n+k)r) - floor((n+k)r) - floor(n r)`. -/
noncomputable def sWord (r : ℝ) (k n : ℕ) : ℤ :=
  ⌊(2 * (n : ℝ) + k) * r⌋ - ⌊((n : ℝ) + k) * r⌋ - ⌊(n : ℝ) * r⌋

theorem main : ∀ r : ℝ, Irrational r → 0 < r → ∀ k n : ℕ, 1 ≤ k → 1 ≤ n →
    (sWord r k n = 0 ∨ sWord r k n = 1) ∧
    (sWord r k n = 1 ↔
      (((1 - Int.fract ((k : ℝ) * r)) / 2 ≤ Int.fract ((n : ℝ) * r) ∧
          Int.fract ((n : ℝ) * r) < 1 - Int.fract ((k : ℝ) * r)) ∨
        1 - Int.fract ((k : ℝ) * r) / 2 ≤ Int.fract ((n : ℝ) * r))) := by
  sorry

end OMA.S_arxiv_2611_36940
