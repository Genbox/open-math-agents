import OMAStatements.S_mse_2886597

theorem OMA.solution : type_of% @OMA.S_mse_2886597.main := by
  intro n u s t hu hs h
  have hidentity : t/u = (2*n^2-t)/(s-u) := by
    apply (div_eq_div_iff hu hs).2
    linear_combination h
  refine ⟨hidentity, ?_⟩
  intro hsum a ha
  rw [hsum, add_sub_cancel_left, div_one] at hidentity
  exact hidentity.symm.trans ha