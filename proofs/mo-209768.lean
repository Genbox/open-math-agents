import OMAStatements.S_mo_209768

theorem OMA.solution : type_of% @OMA.S_mo_209768.main := by
  intro a b
  have hderiv : deriv (fun t : ℝ => a * t + b) = fun _ => a := by
    funext x
    simpa using (((hasDerivAt_id x).const_mul a).add_const b).deriv
  have hsqrt : 0 < Real.sqrt (1 + a ^ 2) :=
    Real.sqrt_pos.2 (by nlinarith [sq_nonneg a])
  have hlen : ∀ x : ℝ,
      (∫ t in (0 : ℝ)..x, Real.sqrt (1 + (deriv (fun u : ℝ => a * u + b) t) ^ 2)) =
        x * Real.sqrt (1 + a ^ 2) := by
    intro x
    simp [hderiv, smul_eq_mul, mul_comm]
  constructor
  · intro x
    simp [hderiv]
  · intro s
    refine ⟨s / Real.sqrt (1 + a ^ 2), ?_, ?_⟩
    · dsimp only
      rw [hlen]
      exact div_mul_cancel₀ _ (ne_of_gt hsqrt)
    · intro y hy
      rw [hlen] at hy
      apply (eq_div_iff (ne_of_gt hsqrt)).2
      exact hy