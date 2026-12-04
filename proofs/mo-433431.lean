import OMAStatements.S_mo_433431

theorem OMA.solution : type_of% @OMA.S_mo_433431.main := by
  constructor
  · intro x y h
    change 2*x = 2*y at h
    omega
  constructor
  · intro x
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, by ring⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y, by ring⟩
  · intro h
    have hz : (2 : ZMod 2) = 0 := by decide
    have he : (0 : ZMod 2) = 1 := h (by simp [hz])
    norm_num at he