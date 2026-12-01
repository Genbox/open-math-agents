import OMAStatements.S_mo_211499

theorem OMA.solution : type_of% @OMA.S_mo_211499.main := by
  constructor
  · intro x
    refine ⟨?_, ?_, Real.hasDerivAt_sin x⟩
    · convert (hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x) using 1 <;> (try simp only [zero_sub, neg_neg]) <;> first | rfl | (ext z; simp)
    · convert (Real.hasDerivAt_cos x).neg using 1 <;> (try simp only [neg_neg]) <;> first | rfl | (ext z; simp)
  · constructor
    · intro x
      simp [Real.cos_add_two_pi]
    · norm_num