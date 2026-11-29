import OMAStatements.S_arxiv_2611_33667

open OMA.S_arxiv_2611_33667 Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_33667.main := by
  intro ι _ _ A u v a b hA
  let U : Matrix ι (Fin 2) ℂ := fun i j => (![u, v] : Fin 2 → ι → ℂ) j i
  let V : Matrix (Fin 2) ι ℂ := fun i j => (![a, b] : Fin 2 → ℂ) i * (![u, v] : Fin 2 → ι → ℂ) i j
  have hupdate : A + a • Matrix.vecMulVec u u + b • Matrix.vecMulVec v v = A + U * V := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two]
    simp [Matrix.vecMulVec, U, V]
    ring
  have hfactor : A + U * V = A * (1 + (A⁻¹ * U) * V) := by
    rw [mul_add, mul_one, ← Matrix.mul_assoc A, ← Matrix.mul_assoc A,
      Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA), Matrix.one_mul]
  have hentry (i j : Fin 2) :
      (V * (A⁻¹ * U)) i j =
        (![a,b] : Fin 2 → ℂ) i * pairing A ((![u,v] : Fin 2 → ι → ℂ) i)
          ((![u,v] : Fin 2 → ι → ℂ) j) := by
    simp_rw [Matrix.mul_apply]
    simp only [V, U, pairing, Matrix.mulVec, dotProduct,
      Finset.mul_sum, mul_assoc]
  rw [hupdate, hfactor, Matrix.det_mul, Matrix.det_one_add_mul_comm, Matrix.det_fin_two]
  congr 1
  simp [hentry] <;> ring