import OMAStatements.S_mo_201486

theorem OMA.solution : type_of% @OMA.S_mo_201486.main := by
  constructor
  · intro x y h
    rcases le_total (x^2) (y^2) with hxy | hyx
    · rw [min_eq_left hxy]; nlinarith
    · rw [min_eq_right hyx]; nlinarith
  · refine ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2, ?_, ?_⟩
    · have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
      nlinarith
    · rw [min_self]
      have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
      nlinarith