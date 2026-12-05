import OMAStatements.S_mo_449753

open OMA.S_mo_449753

theorem OMA.solution : type_of% @OMA.S_mo_449753.main := by
  constructor
  · intro n x
    constructor
    · exact le_max_left _ _
    · unfold bump
      apply max_le (by norm_num)
      have := abs_nonneg (x - ((n : ℝ) + 1))
      linarith
  · intro m n hmn
    refine ⟨(m : ℝ) + 1, by positivity, ?_⟩
    have habs : 1 ≤ |((m : ℝ) + 1) - ((n : ℝ) + 1)| := by
      rcases lt_or_gt_of_ne hmn with h | h
      · have h' : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have h' : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]
        linarith
    have hz : bump n ((m : ℝ) + 1) = 0 := by
      unfold bump
      exact max_eq_left (by linarith)
    rw [hz]
    simp [bump]