import OMAStatements.S_mo_181135

open OMA.S_mo_181135

theorem OMA.solution : type_of% @OMA.S_mo_181135.main := by
  intro n k a b F h
  let X : Matrix (Fin n) (Fin n) ℂ := fun i l => F i l / (∑ j, a j i * b j l)
  have hop (Y : Matrix (Fin n) (Fin n) ℂ) (i l : Fin n) :
      op a b Y i l = (∑ j, a j i * b j l) * Y i l := by
    simp only [op, Matrix.sum_apply, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hformula (Y : Matrix (Fin n) (Fin n) ℂ) (hY : op a b Y = F) (i l : Fin n) :
      Y i l = F i l / (∑ j, a j i * b j l) := by
    apply (eq_div_iff (h i l)).2
    have hentry := congrFun (congrFun hY i) l
    rw [hop] at hentry
    simpa [mul_comm] using hentry
  constructor
  · refine ⟨X, ?_, ?_⟩
    · ext i l
      rw [hop]
      dsimp [X]
      field_simp [h i l]
    · intro Y hY
      ext i l
      exact hformula Y hY i l
  · exact hformula