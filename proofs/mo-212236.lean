import OMAStatements.S_mo_212236

 theorem OMA.solution : type_of% @OMA.S_mo_212236.main := by
  intro E _ _ f hc hn hh x
  have hzero : f 0 = 0 := by simpa using hh 0 (le_refl 0) x
  have h := hc.2 (Set.mem_univ x) (Set.mem_univ (-x)) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) + 1/2 = 1)
  have hsum : (1/2:ℝ) • x + (1/2:ℝ) • (-x) = 0 := by simp
  rw [hsum, hzero] at h
  simp only [smul_eq_mul] at h
  have hn1 := hn x
  have hn2 := hn (-x)
  nlinarith