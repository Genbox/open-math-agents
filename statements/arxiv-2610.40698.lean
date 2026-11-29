import Mathlib

/-!
# An irrationality criterion from small linear forms
Archan Chattopadhyay and Chandan Chattopadhyay, Theorem 3: if nonzero
integer linear forms in a real number are bounded by a sequence tending to
zero, then the real number is irrational. Rationality is expressed by
non-equality to every rational cast into the reals.
Source: https://arxiv.org/abs/2610.40698, Theorem 3.
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_arxiv_2610_40698

theorem main (x : ℝ) (a b : ℕ → ℤ) (ε : ℕ → ℝ)
    (ha : ∀ m, a m ≠ 0)
    (h : ∀ m, 0 < |(a m : ℝ)*x - b m| ∧ |(a m : ℝ)*x - b m| ≤ ε m)
    (hε : Filter.Tendsto ε Filter.atTop (nhds 0)) :
    ∀ q : ℚ, x ≠ q := by sorry

end OMA.S_arxiv_2610_40698