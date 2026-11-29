import Mathlib

/-!
# A two-coordinate inequality for the dyadic Bellman estimate

Source: https://arxiv.org/abs/2611.20497, Lemma 6.13, Daewon Chung.

For nonnegative unit vectors with two coordinates, the deficit in their
dot product and the cubed coordinate products bound the square of the
imbalance of the first vector.
-/

namespace OMA.S_arxiv_2611_20497

theorem main : ∀ x y u v : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ u → 0 ≤ v →
    x^2+y^2=1 → u^2+v^2=1 →
    (x^2-y^2)^2 ≤ 21*(1-x*u-y*v) + 4*((x*u)^3+(y*v)^3)-1 := by
  sorry

end OMA.S_arxiv_2611_20497