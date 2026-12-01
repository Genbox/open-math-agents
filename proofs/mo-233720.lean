import OMAStatements.S_mo_233720

theorem OMA.solution : type_of% @OMA.S_mo_233720.main := by
  intro E _ _ x y h
  have hp : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 :=
    by simpa [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_real h
  refine ⟨hp, ?_⟩
  constructor
  · intro hlt hy
    subst y
    simpa using hlt
  · intro hy
    have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hx := norm_nonneg x
    have hxy := norm_nonneg (x + y)
    nlinarith