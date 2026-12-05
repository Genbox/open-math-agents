import OMAStatements.S_mo_307750

theorem OMA.solution : type_of% @OMA.S_mo_307750.main := by
  intro y
  have hd : deriv (fun x : ℝ => (x + y - 1) ^ 2) = fun x => 2 * (x + y - 1) := by
    funext x
    have h : HasDerivAt (fun x : ℝ => (x + y - 1) ^ 2) (2 * (x + y - 1)) x := by
      change HasDerivAt ((fun x : ℝ => x + y - 1) ^ 2) (2 * (x + y - 1)) x
      simpa [mul_comm] using (((hasDerivAt_id x).add_const y).sub_const 1).pow 2
    exact h.deriv
  constructor
  · ring
  constructor
  · rw [hd]
    have h : HasDerivAt (fun x : ℝ => 2 * (x + y - 1)) 2 (1 - y) := by
      simpa using ((((hasDerivAt_id (1 - y)).add_const y).sub_const 1).const_mul 2)
    exact h.deriv
  · simp