import OMAStatements.S_mo_158383

 theorem OMA.solution : type_of% @OMA.S_mo_158383.main := by
  intro α _ s f hf M hM
  have hc : IsClosed {x : α | |f x| ≤ M} := isClosed_le hf.abs continuous_const
  exact closure_minimal hM hc