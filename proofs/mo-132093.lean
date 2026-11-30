import OMAStatements.S_mo_132093

theorem OMA.solution : type_of% @OMA.S_mo_132093.main := by
  constructor
  · intro x0 x1 y0 y1; ring
  · intro a b c d h
    have h1 := h 1 0 1 0
    have h2 := h 1 0 0 1
    have h3 := h 0 1 1 0
    have h4 := h 0 1 0 1
    norm_num at h1 h2 h3 h4
    exact ⟨h1,h2,h3,h4⟩