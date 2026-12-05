import OMAStatements.S_mo_64159

theorem OMA.solution : type_of% @OMA.S_mo_64159.main := by
  intro x y h hx
  have hx1 : x=1 := by linear_combination hx
  subst x
  have hy2 : y^2=0 := by linear_combination h
  have hy : y=0 := mul_self_eq_zero.mp (by simpa [pow_two] using hy2)
  simp [hy]