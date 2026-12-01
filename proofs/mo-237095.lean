import OMAStatements.S_mo_237095

theorem OMA.solution : type_of% @OMA.S_mo_237095.main := by
  intro n x
  have hc : deriv (fun t : ℝ => Real.cos ((n:ℝ)*t)) = fun t => -(n:ℝ)*Real.sin ((n:ℝ)*t) := by
    funext t
    simp (disch := fun_prop) [deriv_cos, mul_comm]
  have hs : deriv (fun t : ℝ => Real.sin ((n:ℝ)*t)) = fun t => (n:ℝ)*Real.cos ((n:ℝ)*t) := by
    funext t
    simp (disch := fun_prop) [deriv_sin, mul_comm]
  rw [hc, hs]
  simp (disch := fun_prop) [deriv_sin, deriv_cos, mul_add, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  <;> try ring
  <;> tauto