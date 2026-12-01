import OMAStatements.S_mo_225490
import Mathlib

open scoped Matrix.Norms.L2Operator

theorem blockDiag_norm_le {r n : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) :
    ‖Matrix.blockDiagonal (fun _ : Fin n => A)‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  change ‖WithLp.toLp 2 ((Matrix.blockDiagonal (fun _ : Fin n => A)).mulVec x.ofLp)‖ ≤ _
  have key : ‖WithLp.toLp 2 ((Matrix.blockDiagonal (fun _ : Fin n => A)).mulVec x.ofLp)‖ ^ 2
      ≤ (‖A‖ * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    rw [← Finset.univ_product_univ, Finset.sum_product_right, Finset.sum_product_right]
    refine Finset.sum_le_sum fun k _ => ?_
    have h := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 (fun j => x.ofLp (j, k)))
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
    simp only [Matrix.blockDiagonal_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at h2 ⊢
    simp at h2 ⊢
    rw [← Finset.mul_sum]
    exact h2
  exact le_of_sq_le_sq (by simpa using key) (by positivity)

theorem traceFree_bd {r n : ℕ} (hr : 0 < r) (hn : 0 < n) (A : Matrix (Fin r) (Fin r) ℂ) :
    OMA.S_mo_225490.traceFree (Matrix.blockDiagonal (fun _ : Fin n => A)) =
      Matrix.blockDiagonal (fun _ : Fin n => OMA.S_mo_225490.traceFree A) := by
  unfold OMA.S_mo_225490.traceFree
  have h1 : (Matrix.blockDiagonal (fun _ : Fin n => A)).trace = n * A.trace := by
    simp [Matrix.trace, Matrix.diag, Matrix.blockDiagonal_apply, Fintype.sum_prod_type, Finset.mul_sum]
  have hrn : ((Fintype.card (Fin r × Fin n) : ℕ) : ℂ) = r * n := by simp
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [h1, hrn]
  have : (n : ℂ) * A.trace / (r * n) = A.trace / r := by field_simp
  rw [this]
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases h : a = b <;> simp [Matrix.blockDiagonal_apply, Matrix.one_apply, h, Matrix.sub_apply]

theorem OMA.solution : type_of% @OMA.S_mo_225490.main := by
  intro r n hr hn A
  rw [traceFree_bd hr hn]
  exact (blockDiag_norm_le _).trans le_rfl
