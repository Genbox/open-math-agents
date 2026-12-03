import OMAStatements.S_mo_329929

open intervalIntegral

theorem OMA.solution : type_of% @OMA.S_mo_329929.main := by
  intro M hM
  refine ⟨fun x _ => (M+1)*x, ?_, ?_, ?_⟩
  · simp
  · intro x y
    refine ⟨?_, ?_, by ring⟩
    · simpa using (hasDerivAt_id x).const_mul (M+1)
    · simpa using hasDerivAt_const y ((M+1)*x)
  · have hpos : 0 ≤ M+1 := by linarith
    simp [abs_of_nonneg hpos, integral_const]