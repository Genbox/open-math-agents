import OMAStatements.S_mo_150708

theorem OMA.solution : type_of% @OMA.S_mo_150708.main := by
  constructor
  · intro z
    have h : deriv (fun w : ℂ => w ^ 4) = fun w => 4 * w ^ 3 := by
      funext w
      simpa using ((hasDerivAt_id w).pow 4).deriv
    rw [h]
    simp [deriv_const_mul, deriv_pow]
    ring
  · intro x
    simp [Matrix.det_diagonal, Fin.prod_univ_succ]
    ring