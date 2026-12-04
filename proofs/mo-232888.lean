import OMAStatements.S_mo_232888

theorem OMA.solution : type_of% @OMA.S_mo_232888.main := by
  intro u v x hu hv
  have h : ∀ ε : ℝ, deriv (fun y => u y + ε * v y) x = deriv u x + ε * deriv v x := by
    intro ε
    rw [deriv_fun_add hu (hv.const_mul ε), deriv_const_mul]
    exact hv
  simp_rw [h]
  simp
  ring