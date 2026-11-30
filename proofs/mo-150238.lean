import OMAStatements.S_mo_150238

open OMA.S_mo_150238

theorem OMA.solution : type_of% @OMA.S_mo_150238.main := by
  constructor
  · intro t
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [M, N, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [M, N, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [N]
  · intro b
    refine ⟨|b|+1, by positivity, ?_⟩
    simp [N]
    have h := neg_abs_le b
    linarith