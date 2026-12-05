import OMAStatements.S_mo_275306

open intervalIntegral

theorem OMA.solution : type_of% @OMA.S_mo_275306.main := by
  intro alpha N ha0 ha1 hN
  have h1 : -1 < -alpha := by linarith
  have h2 : -1 < 1-alpha := by linarith
  rw [integral_rpow (Or.inl h1), integral_rpow (Or.inl h2)]
  have hzero1 : (0 : ℝ) ^ (-alpha + 1) = 0 := Real.zero_rpow (by linarith : -alpha + 1 ≠ 0)
  have hzero2 : (0 : ℝ) ^ (1-alpha + 1) = 0 := Real.zero_rpow (by linarith : 1-alpha + 1 ≠ 0)
  rw [hzero1, hzero2]
  have hpow : N * N ^ (1-alpha) = N ^ (2-alpha) := by
    rw [mul_comm, ← Real.rpow_add_one hN.ne']
    congr 1 <;> ring
  have h1ne : 1-alpha ≠ 0 := by linarith
  have h2ne : 2-alpha ≠ 0 := by linarith
  have he1 : -alpha + 1 = 1-alpha := by ring
  have he2 : 1-alpha + 1 = 2-alpha := by ring
  rw [he1, he2]
  field_simp
  simp only [sub_zero]
  rw [hpow]
  ring