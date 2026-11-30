import Mathlib

/-!
# Equality rigidity on a bounded simplex

Source: https://arxiv.org/abs/2611.22578, Lemma 1.3.
Authors: Linbin Li, Yong Xia, and Zhuoyi Xu.

For a nonnegative vector of sum one whose entries are bounded above by c,
equality of its squared norm with c forces every entry to be zero or c.
This is the coordinate-rigidity step; the separate derivation of the bound
and the resulting exact-cover assertion are omitted.
-/

namespace OMA.S_arxiv_2611_22578

theorem main : ∀ (n : ℕ) (z : Fin n → ℝ) (c : ℝ),
    (∀ i, 0 ≤ z i ∧ z i ≤ c) →
    (∑ i, z i) = 1 → (∑ i, z i ^ 2) = c →
    ∀ i, z i = 0 ∨ z i = c := by
  sorry

end OMA.S_arxiv_2611_22578