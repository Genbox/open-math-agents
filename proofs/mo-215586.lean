import OMAStatements.S_mo_215586

theorem OMA.solution : type_of% @OMA.S_mo_215586.main := by
  intro n A B hA
  have hd : A⁻¹.det * A.det = 1 := by
    rw [← Matrix.det_mul, Matrix.nonsing_inv_mul A hA]
    simp
  rw [Matrix.det_mul]
  calc
    (A⁻¹).det * B.det * A.det = ((A⁻¹).det * A.det) * B.det := by ring
    _ = B.det := by rw [hd]; ring