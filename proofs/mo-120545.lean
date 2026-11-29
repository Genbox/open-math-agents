import OMAStatements.S_mo_120545

theorem OMA.solution : type_of% @OMA.S_mo_120545.main := by
  intro a b c d u v x h1 h2
  rw [div_add_div u v h1 h2, div_eq_zero_iff]
  simp [h1, h2, mul_comm]