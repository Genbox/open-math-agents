import OMAStatements.S_mo_424041

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_424041.main := by
  intro n k A hRank hOnes x hx
  let v : Fin n → ℝ := fun _ => 1
  have hv : A.transpose.mulVec v = 0 := by
    have he := Matrix.ker_mulVecLin_transpose_mul_self A.transpose
    rw [Matrix.transpose_transpose] at he
    have hm : v ∈ LinearMap.ker (A * A.transpose).mulVecLin := by
      exact LinearMap.mem_ker.mpr hOnes
    rw [he] at hm
    exact LinearMap.mem_ker.mp hm
  have hs : ∑ i, A.mulVec x i = 0 := by
    calc
      _ = v ⬝ᵥ (A *ᵥ x) := by simp [dotProduct, v]
      _ = (A.transpose *ᵥ v) ⬝ᵥ x := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]
      _ = 0 := by rw [hv, zero_dotProduct]
  have hz : A.mulVec x = 0 := by
    funext i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hx j)).mp hs i (Finset.mem_univ i)
  rw [Matrix.rank_self_mul_transpose] at hRank
  change Module.finrank ℝ (LinearMap.range A.mulVecLin) = k at hRank
  have hK := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [hRank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hK
  have hbot : LinearMap.ker A.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (by omega)
  have hmem : x ∈ LinearMap.ker A.mulVecLin := LinearMap.mem_ker.mpr hz
  simpa [hbot] using hmem