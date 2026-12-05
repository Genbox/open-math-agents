import OMAStatements.S_mo_210195

theorem OMA.solution : type_of% @OMA.S_mo_210195.main := by
  intro c x y
  constructor
  · rintro ⟨h, hx, hy⟩
    have hx0 : x = 0 := by simpa using hx
    have hy0 : y = 0 := by simpa using hy
    refine ⟨hx0, hy0, ?_⟩
    simpa [hx0, hy0] using h
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num