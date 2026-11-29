import Mathlib

/-!
# Carathéodory's theorem

Source: https://arxiv.org/abs/2610.22829, Theorem 1.

If the origin belongs to the convex hull of a finite set in d-dimensional
Euclidean space, it belongs to the convex hull of at most d + 1 of its points.
-/

namespace OMA.S_arxiv_2610_22829

theorem main : ∀ (d : ℕ) (V : Finset (Fin d → ℝ)),
    (0 : Fin d → ℝ) ∈ convexHull ℝ (V : Set (Fin d → ℝ)) →
    ∃ T : Finset (Fin d → ℝ), T ⊆ V ∧ T.card ≤ d + 1 ∧
      (0 : Fin d → ℝ) ∈ convexHull ℝ (T : Set (Fin d → ℝ)) := by
  sorry

end OMA.S_arxiv_2610_22829