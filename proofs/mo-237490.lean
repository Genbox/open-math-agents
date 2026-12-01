import OMAStatements.S_mo_237490

theorem OMA.solution : type_of% @OMA.S_mo_237490.main := by
  intro r hr
  have hp : 0 < Real.exp (-r) := Real.exp_pos _
  have hlt : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  nlinarith