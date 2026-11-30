import Mathlib

/-!
# Diophantine tuples of star numbers: congruence obstructions

Source: https://arxiv.org/abs/2610.27033, Proposition 1.3 and Theorem 1.7
(Diophantine tuples involving star numbers)
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The `n`-th star number is `S_n = 6 n (n - 1) + 1` (`n ≥ 1`). A set of positive integers is a
`D(k)`-tuple if the product of any two distinct elements, increased by `k`, is a perfect square.

* Proposition 1.3: if `{S_a, S_b}` is a `D(k)`-pair, then `k ≡ 0, 3, 8, 11 (mod 12)`.
* Theorem 1.7: if `k ≡ 12, 20 (mod 24)` or `k ≡ 23, 32 (mod 36)`, then no three star numbers
  `{S_a, S_b, S_c}` form a `D(k)`-triple.

Formalization notes: the squares are perfect squares of integers (`k` may be negative), the indices
satisfy `1 ≤ a < b` (`< c`), so the star numbers are distinct, and `main` states both results
together. The remaining results of the paper (existence of infinitely many pairs, the extension
theorems and the modified star `D(1)`-tuples) are not covered.
-/

namespace OMA.S_arxiv_2610_27033

/-- The `n`-th star number `6 n (n - 1) + 1`, as an integer. -/
def starNum (n : ℕ) : ℤ := 6 * (n : ℤ) * ((n : ℤ) - 1) + 1

theorem main :
    (∀ (k : ℤ) (a b : ℕ), 1 ≤ a → a < b → (∃ m : ℤ, starNum a * starNum b + k = m ^ 2) →
      k % 12 = 0 ∨ k % 12 = 3 ∨ k % 12 = 8 ∨ k % 12 = 11) ∧
    (∀ (k : ℤ) (a b c : ℕ), 1 ≤ a → a < b → b < c →
      (k % 24 = 12 ∨ k % 24 = 20 ∨ k % 36 = 23 ∨ k % 36 = 32) →
      ¬ ((∃ m : ℤ, starNum a * starNum b + k = m ^ 2) ∧ (∃ m : ℤ, starNum a * starNum c + k = m ^ 2) ∧
         (∃ m : ℤ, starNum b * starNum c + k = m ^ 2))) := by
  sorry

end OMA.S_arxiv_2610_27033
