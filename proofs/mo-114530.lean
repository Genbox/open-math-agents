import OMAStatements.S_mo_114530

theorem OMA.solution : type_of% @OMA.S_mo_114530.main := by
  intro h
  have hp : (1 : ℝ) ∈ {x : ℝ | |x| = 1} := by norm_num
  have hm : (-1 : ℝ) ∈ {x : ℝ | |x| = 1} := by norm_num
  have hz := h hp hm (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num)
  norm_num at hz