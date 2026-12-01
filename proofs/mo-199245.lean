import OMAStatements.S_mo_199245

theorem OMA.solution : type_of% @OMA.S_mo_199245.main := by
  intro x y
  constructor
  · rintro ⟨hx, hy⟩
    have hf : (y - 2) * (y + 1) ^ 2 = 0 := by linear_combination hy + y * hx
    rcases mul_eq_zero.mp hf with h | h
    · have hy' : y = 2 := sub_eq_zero.mp h
      left
      subst y
      constructor
      · linear_combination -hx
      · rfl
    · have hh : (y + 1) * (y + 1) = 0 := by simpa [pow_two] using h
      have hy' : y = -1 := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hh).elim id id)
      right
      subst y
      constructor
      · linear_combination -hx
      · rfl
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num