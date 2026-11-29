import OMAStatements.S_arxiv_2611_02068

open OMA.S_arxiv_2611_02068

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_02068.main := by
  intro n Q hhom hmin x
  have qzero : Q 0 = 0 := by
    have h := hhom 0 (0 : Fin n → ℝ)
    simpa using h
  rcases Metric.mem_nhds_iff.mp hmin with ⟨ε, hε, hball⟩
  let t : ℝ := ε / (2 * (‖x‖ + 1))
  have ht : 0 < t := by dsimp [t]; positivity
  have hden : 0 < 2 * (‖x‖ + 1) := by positivity
  have hdist : dist (t • x) (0 : Fin n → ℝ) < ε := by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (le_of_lt ht)]
    dsimp [t]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith [norm_nonneg x]
  have hq := hball hdist
  change Q 0 ≤ Q (t • x) at hq
  rw [qzero, hhom] at hq
  have ht2 : 0 < t^2 := sq_pos_of_pos ht
  rw [qzero]
  nlinarith