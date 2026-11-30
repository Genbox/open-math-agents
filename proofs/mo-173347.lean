import OMAStatements.S_mo_173347

theorem OMA.solution : type_of% @OMA.S_mo_173347.main := by
  constructor
  · intro x y x' y' hx0 hx1 hy0 hy1 hx'0 hx'1 hy'0 hy'1
    have h1 : 0 ≤ (2 + x - x')*(2 - x + x') := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ (1 + y - y')*(1 - y + y') := mul_nonneg (by linarith) (by linarith)
    nlinarith
  · exact ⟨0,0,2,1, by norm_num⟩