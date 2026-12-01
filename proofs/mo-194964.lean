import OMAStatements.S_mo_194964

theorem OMA.solution : type_of% @OMA.S_mo_194964.main := by
  refine ⟨(fun t i => if i = 0 then -t else 0), ?_, ?_, ?_⟩
  · intro t i
    by_cases h : i = 0
    · simp only [h, if_pos]
      convert (hasDerivAt_id t).neg using 1 <;> (try simp only [id_eq]) <;> first | rfl | (ext z; simp)
    · simp only [h, if_false]
      exact hasDerivAt_const t (0 : ℝ)
  · intro i
    change 0 ≤ (if i = 0 then -(0 : ℝ) else 0)
    split_ifs <;> norm_num
  · intro t ht
    refine ⟨0, ?_⟩
    change (if (0 : Fin 4) = 0 then -t else 0) < 0
    simpa using neg_lt_zero.mpr ht