import OMAStatements.S_mo_124417

theorem OMA.solution : type_of% @OMA.S_mo_124417.main := by
  refine ⟨AddSubgroup.zmultiples (1:ℚ), ?_, ?_⟩
  · exact AddSubgroup.mem_zmultiples (1:ℚ)
  · intro h
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp h
    have hzq : (z:ℚ) = 1/2 := by simpa using hz
    have hi : (2*z:ℤ) = 1 := by
      exact_mod_cast (show (2:ℚ)*(z:ℚ)=1 by linarith)
    omega