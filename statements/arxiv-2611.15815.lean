import Mathlib

/-!
# Explicit formula for Campbell's variable-depth recurrence

Source: https://arxiv.org/abs/2611.15815, Theorem 4 (Campbell recurrence, Definition 1).

Authors: Benoit Cloitre, Haobo Ma, Wenlin Zhang ("Meta-Nested Recurrences").

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Campbell's recurrence is `b 1 = 1` and, for `n >= 2`, `b n = T_n^{b (n-1)} (n-1)` where
`T_n x = n - b x` and the exponent means that many applications of `T_n`.
The paper's Theorem 4 states that for `n >= 2` and the power of three `s` with
`2 s <= n < 6 s` (n even), respectively `3 s <= n < 9 s` (n odd), one has
`b n = min (n - s) (3 s)` (n even), respectively `b n = max (2 s) (n - 3 s)` (n odd).

Formalization notes: `b` is any function `N -> N` satisfying the recurrence (so the claim is
the uniqueness-with-formula form of the theorem: every solution is given by the formula);
natural-number subtraction is used in `T_n`, which agrees with integer subtraction because the
paper shows `1 <= b x <= x - 1` for `2 <= x`. The scale `s = 3^k` is quantified over all `k`
in the stated ranges (the ranges partition the even resp. odd indices, so `s` is unique).
Existence of a solution of the recurrence is not part of this statement.
-/

namespace OMA.S_arxiv_2611_15815

/-- Campbell's recurrence: `b 1 = 1` and `b n = T_n^{b(n-1)} (n-1)` with `T_n x = n - b x`. -/
def IsCampbell (b : ℕ → ℕ) : Prop :=
  b 1 = 1 ∧ ∀ n : ℕ, 2 ≤ n → b n = (fun x => n - b x)^[b (n - 1)] (n - 1)

theorem main : ∀ b : ℕ → ℕ, IsCampbell b → ∀ n k : ℕ, 2 ≤ n →
    (Even n → 2 * 3 ^ k ≤ n → n < 6 * 3 ^ k → b n = min (n - 3 ^ k) (3 * 3 ^ k)) ∧
    (Odd n → 3 * 3 ^ k ≤ n → n < 9 * 3 ^ k → b n = max (2 * 3 ^ k) (n - 3 * 3 ^ k)) := by
  sorry

end OMA.S_arxiv_2611_15815
