import Mathlib

/-!
# A sequence potentially consisting of only integers: the first terms

Source: https://mathoverflow.net/questions/323963
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question defines `b_n = (b_{n-1}+1)(b_{n-2}+1)(b_{n-3}+1)(b_{n-4}+1) / b_{n-5}` with
`b_0 = ... = b_4 = 1`, asks whether `b_n` is an integer for all `n`, and reports that the author's
program found `b_n ∈ ℤ` for `0 ≤ n ≤ 36`.

Formalization notes:
* The sequence is defined over `ℚ` exactly as in the question.
* Formalized: only the finite case `0 ≤ n ≤ 24` of the reported computation (every `b_n` with
  `n ≤ 24` is an integer; the terms have several hundred thousand digits by then, so the full range
  `n ≤ 36` is not checked). The question itself (all `n`) is NOT formalized or settled.
-/

namespace OMA.S_mo_323963

def b : ℕ → ℚ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | n + 5 => (b (n + 4) + 1) * (b (n + 3) + 1) * (b (n + 2) + 1) * (b (n + 1) + 1) / b n

theorem main : ∀ n : ℕ, n ≤ 24 → ∃ z : ℤ, b n = z := by sorry

end OMA.S_mo_323963
