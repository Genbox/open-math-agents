import OMAStatements.S_mo_214515

theorem OMA.solution : type_of% @OMA.S_mo_214515.main := by
  constructor
  · intro a b c ha hb hc
    constructor
    · field_simp
    constructor
    · simp [ha, hb]
    · simp [hb]
  · norm_num