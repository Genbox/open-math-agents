import OMAStatements.S_mo_212246

theorem OMA.solution : type_of% @OMA.S_mo_212246.main := by
  intro H inst ip x y
  have h₁ : ‖-x+y‖ = ‖x-y‖ := by
    rw [show -x+y = -(x-y) by abel, norm_neg]
  have h₂ : ‖-x-y‖ = ‖x+y‖ := by
    rw [show -x-y = -(x+y) by abel, norm_neg]
  rw [h₁, h₂, norm_add_sq_real, norm_sub_sq_real]
  ring