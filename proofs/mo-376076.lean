import OMAStatements.S_mo_376076

theorem OMA.solution : type_of% @OMA.S_mo_376076.main := by
  intro c hc
  refine ⟨-c, by linarith, (fun _ => 1), (fun _ => 0), rfl, ?_, rfl, rfl⟩
  intro x
  constructor
  · exact hasDerivAt_const x 1
  · simpa using (hasDerivAt_const x (0 : ℝ))