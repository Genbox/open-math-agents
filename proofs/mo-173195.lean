import OMAStatements.S_mo_173195

theorem OMA.solution : type_of% @OMA.S_mo_173195.main := by
  intro u hu
  have h : HasSum (fun n : ℕ => (2*u)^n) (1-2*u)⁻¹ := hasSum_geometric_of_norm_lt_one hu
  simpa [Finset.prod_const, mul_pow, one_add_one_eq_two] using h