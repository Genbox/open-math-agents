import OMAStatements.S_mo_172071

open OMA.S_mo_172071

theorem OMA.solution : type_of% @OMA.S_mo_172071.main := by
  have hd : P.degree = 2 := by
    unfold P
    compute_degree!
  rw [Polynomial.discr_of_degree_eq_two hd]
  have hmon : Q.Monic := by
    unfold Q
    simpa using (Polynomial.monic_X_sub_C (1 : ℚ))
  refine ⟨?_, ?_, hmon, ?_, ?_, ?_⟩ <;> norm_num [P, Q]