import OMAStatements.S_mo_430668

theorem OMA.solution : type_of% @OMA.S_mo_430668.main := by
  intro K _
  constructor
  · intro a b c d ha h1 h2
    constructor
    · field_simp
      linear_combination h1
    · field_simp
      linear_combination a * h2 + b * h1
  · intro a t
    exact ⟨by ring, by ring, by ring⟩