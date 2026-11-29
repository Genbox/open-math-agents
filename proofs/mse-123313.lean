import OMAStatements.S_mse_123313

open OMA.S_mse_123313

theorem OMA.solution : type_of% @OMA.S_mse_123313.main := by
  unfold horizontal vertical separated vertex
  refine ⟨?_,?_,rfl,rfl,rfl,rfl⟩ <;> decide +kernel