import OMAStatements.S_mo_123038

theorem OMA.solution : type_of% @OMA.S_mo_123038.main := by
  intro x y h
  have h0 : 1-x^2-y^2 ≠ 0 := by nlinarith
  have h1 : 1+(x^2+y^2)/(1-x^2-y^2) ≠ 0 := by
    have hpos : 0 < 1-x^2-y^2 := by linarith
    positivity
  field_simp
  <;> ring