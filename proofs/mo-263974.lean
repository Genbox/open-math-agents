import OMAStatements.S_mo_263974

theorem OMA.solution : type_of% @OMA.S_mo_263974.main := by
  intro R inst x y
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]
  · simp [Matrix.det_fin_two]
  · constructor
    · intro h
      have hh := congrArg (fun A : Matrix (Fin 2) (Fin 2) R => A 0 1) h
      simpa using hh
    · intro h
      subst y
      rfl