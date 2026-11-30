import OMAStatements.S_mo_138619

theorem OMA.solution : type_of% @OMA.S_mo_138619.main := by
  intro a S
  dsimp only
  have h (n : ℕ) :
      (∑ k ∈ S n, (a k / (k : ℂ)) * Complex.exp ((k : ℂ) * (2 * Real.pi * Complex.I) * (0 : ℝ))) =
      (∑ k ∈ S n, (a k / (k : ℂ)) * Complex.exp ((k : ℂ) * (2 * Real.pi * Complex.I) * (1 : ℝ))) := by
    apply Finset.sum_congr rfl
    intro k hk
    simp [Complex.exp_int_mul_two_pi_mul_I]
  constructor
  · exact h
  · intro f hf
    apply tendsto_nhds_unique (hf 0)
    simpa only [h] using hf 1