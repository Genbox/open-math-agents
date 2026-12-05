import OMAStatements.S_mo_247882

theorem OMA.solution : type_of% @OMA.S_mo_247882.main := by
  constructor
  · intro x y u v hx0 hx1 hy0 hy1 hu0 hu1 hv0 hv1
    have h1 : 0 ≤ (1 + x - u) * (1 - x + u) := by
      apply mul_nonneg <;> linarith
    have h2 : 0 ≤ (1 + y - v) * (1 - y + v) := by
      apply mul_nonneg <;> linarith
    nlinarith
  · norm_num