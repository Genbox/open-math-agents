import OMAStatements.S_mo_161823

theorem OMA.solution : type_of% @OMA.S_mo_161823.main := by
  intro a b c p q r ha h
  constructor
  · field_simp
  constructor
  · field_simp
  · field_simp
    linarith