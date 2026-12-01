import OMAStatements.S_mo_230512

theorem OMA.solution : type_of% @OMA.S_mo_230512.main := by
  intro R _ N U hn h
  exact h 1 N (by omega) (by omega) (by omega)