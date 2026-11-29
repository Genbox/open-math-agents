import OMAStatements.S_arxiv_2611_21833
import Mathlib

open OMA.S_arxiv_2611_21833
open scoped InnerProductSpace

private theorem level_isometry {n m : ℕ} (e : Point m) :
    Isometry (atLevel (n := n) e) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [WithLp.prod_dist_eq_of_L2]
  change Real.sqrt (dist x y ^ 2 + dist e e ^ 2) = dist x y
  simp [Real.sqrt_sq, dist_nonneg]

private theorem volume_atLevel {n m : ℕ} (x y : Point n) (e : Point m) :
    matchedVolume x (atLevel e y) = dist y x / ((m + 1).factorial : ℝ) := by
  let B : Matrix (Fin m) Unit ℝ := fun i _ => e i
  let C : Matrix Unit (Fin m) ℝ := fun _ j => e j
  let D : Matrix Unit Unit ℝ := fun _ _ => ‖y - x‖ ^ 2 + ‖e‖ ^ 2
  have hlast (u : Unit) : matchedEdges x (atLevel e y) (Sum.inr u) = atLevel e (y - x) := by
    change WithLp.toLp 2 (y, e) - WithLp.toLp 2 (x, 0) = WithLp.toLp 2 (y - x, e)
    apply (WithLp.equiv 2 _).injective
    change (y - x, e - 0) = (y - x, e)
    simp
  have hgram :
      (fun i j => ⟪matchedEdges x (atLevel e y) i, matchedEdges x (atLevel e y) j⟫_ℝ :
        Matrix (Fin m ⊕ Unit) (Fin m ⊕ Unit) ℝ) = Matrix.fromBlocks 1 B C D := by
    ext i j
    rcases i with i | ⟨⟩ <;> rcases j with j | ⟨⟩
    · simp [matchedEdges, atLevel, EuclideanSpace.inner_single_left,
        Matrix.one_apply, eq_comm]
    · simp [matchedEdges, atLevel, EuclideanSpace.inner_single_left, B, Matrix.fromBlocks]
    · simp [matchedEdges, atLevel, EuclideanSpace.inner_single_right, C, Matrix.fromBlocks]
    · simp only [hlast]
      simp [D, Matrix.fromBlocks, atLevel, WithLp.prod_norm_sq_eq_of_L2]
  rw [matchedVolume, hgram, Matrix.det_fromBlocks_one₁₁, Matrix.det_unique]
  change Real.sqrt ((‖y - x‖ ^ 2 + ‖e‖ ^ 2) - ∑ i : Fin m, e i * e i) /
      ((m + 1).factorial : ℝ) = _
  have he : ‖e‖ ^ 2 = ∑ i : Fin m, e i * e i := by
    simpa [pow_two] using EuclideanSpace.real_norm_sq_eq e
  rw [← he, add_sub_cancel_right, Real.sqrt_sq (norm_nonneg _), dist_eq_norm]

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_21833.main := by
  intro n m _ _ E
  constructor
  · rw [layers, dimH_iUnion]
    simp only [(level_isometry _).dimH_image]
    simp
  · intro x _
    ext r
    constructor
    · rintro ⟨z, hz, rfl⟩
      simp only [layers, Set.mem_iUnion, Set.mem_image] at hz
      obtain ⟨j, y, hy, rfl⟩ := hz
      exact ⟨y, hy, (volume_atLevel x y (level j)).symm⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨atLevel (level none) y, ?_, volume_atLevel x y _⟩
      exact Set.mem_iUnion.mpr ⟨none, y, hy, rfl⟩