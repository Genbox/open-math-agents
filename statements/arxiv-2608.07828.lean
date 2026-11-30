import Mathlib

/-!
# Unique self-exposure of an optimal shadow

Source: https://arxiv.org/abs/2608.07828, Theorem 3.2.
Authors: Mojtaba Soltanalian and Ahmad Mousavi.

A point of maximum squared norm in a set of finite-dimensional real vectors
uniquely maximizes its own linear functional. The quantitative quadratic
margin and the corresponding characterization of all maximizers are included.
-/

namespace OMA.S_arxiv_2608_07828

noncomputable def dot {n : ℕ} (u v : Fin n → ℝ) : ℝ := ∑ i, u i * v i

theorem main : ∀ (n : ℕ) (S : Set (Fin n → ℝ)) (u : Fin n → ℝ),
    u ∈ S → (∀ v ∈ S, dot v v ≤ dot u u) →
    ∀ v ∈ S,
      2 * (dot u u - dot u v) = (dot u u - dot v v) + dot (u - v) (u - v) ∧
      dot (u - v) (u - v) ≤ 2 * (dot u u - dot u v) ∧
      (dot u v = dot u u ↔ v = u) := by
  sorry

end OMA.S_arxiv_2608_07828