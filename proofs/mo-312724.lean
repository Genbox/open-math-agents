import OMAStatements.S_mo_312724

theorem OMA.solution : type_of% @OMA.S_mo_312724.main := by
  intro α β q hq
  constructor
  · intro h
    have hh := h (Real.exp 1) (Real.exp_pos 1)
    simp only [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul] at hh
    have he := Real.exp_injective hh
    nlinarith [he]
  · intro h t ht
    have he : (1 - α) * (1 - 2 / q) + α * (β - 2 / q) = 1 := by
      nlinarith [h]
    rw [he]