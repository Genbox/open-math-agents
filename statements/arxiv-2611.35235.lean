import Mathlib

/-!
# The eigenvalue region of doubly stochastic matrices near roots of unity

Source: https://arxiv.org/abs/2611.35235, Section 1 and Section 2.1 ("Realising the polygons").
Authors: Brecht Verbeken, Vincent Ginis.

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

A real `N × N` matrix is doubly stochastic if its entries are nonnegative and every row and
column sums to one. `D_N` is the set of complex eigenvalues of such matrices,
`Π_k = conv {e^{2πij/k} : 0 ≤ j < k}` is the convex hull of the `k`-th roots of unity and
`U_N = ⋃_{k=1}^N Π_k`. Section 2.1 of the paper shows `U_N ⊆ D_N` by taking convex combinations
of powers of a cyclic shift on `k` coordinates and an identity block of order `N - k`.

`main` states this inclusion `U_N ⊆ D_N` for every `N`. Not covered: Theorem 1 (equality of
`D_N`, `U_N` and `Π_M` near a root of unity), which is the deep part of the paper.
-/

namespace OMA.S_arxiv_2611_35235

/-- Doubly stochastic real matrices: nonnegative entries, all row and column sums equal to one. -/
def IsDoublyStochastic {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j = 1) ∧ (∀ j, ∑ i, A i j = 1)

/-- The eigenvalue region `D_N` of doubly stochastic matrices of order `N`. -/
def eigRegion (N : ℕ) : Set ℂ :=
  {z | ∃ A : Matrix (Fin N) (Fin N) ℝ, IsDoublyStochastic A ∧
    ∃ v : Fin N → ℂ, v ≠ 0 ∧ (A.map (fun x : ℝ => (x : ℂ))).mulVec v = z • v}

/-- The polygon `Π_k`, the convex hull of the `k`-th roots of unity. -/
def polygon (k : ℕ) : Set ℂ := convexHull ℝ {z : ℂ | z ^ k = 1}

/-- The union `U_N = ⋃_{k=1}^N Π_k`. -/
def unionPolygons (N : ℕ) : Set ℂ := ⋃ k ∈ Finset.Icc 1 N, polygon k

theorem main : ∀ N : ℕ, unionPolygons N ⊆ eigRegion N := by
  sorry

end OMA.S_arxiv_2611_35235
