import OMAStatements.S_mo_176691

theorem OMA.solution : type_of% @OMA.S_mo_176691.main := by
  constructor
  · intro s
    have h : HasDerivAt (fun t : ℝ => 1 - t) ((0 : ℝ) - 1) s :=
      (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
    simpa using h
  · intro s hs
    have h : 1 - s ≠ 0 := sub_ne_zero.mpr hs.symm
    field_simp
    ring