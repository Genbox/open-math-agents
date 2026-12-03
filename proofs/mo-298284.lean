import OMAStatements.S_mo_298284

theorem OMA.solution : type_of% @OMA.S_mo_298284.main := by
  intro c f d hc hf
  constructor
  · have h := hf.mul ((hasDerivAt_id 0).const_rpow hc)
    convert! h using 1 <;> simp [id_eq]
  · intro hc1 hf0 heq
    have hlog : Real.log c ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hc hc1
    have hz : f 0 * Real.log c = 0 := by linarith
    exact (mul_ne_zero hf0 hlog) hz