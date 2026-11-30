import OMAStatements.S_mo_162664

theorem OMA.solution : type_of% @OMA.S_mo_162664.main := by
  intro n Φ φ c hn hne hd hc
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hΦ : Continuous Φ := (show Differentiable ℝ Φ from fun t => (hd t).differentiableAt).continuous
  have hi : IntervalIntegrable (fun t => ((k + 1 : ℕ) : ℝ) * Φ t ^ k * φ t)
      MeasureTheory.volume (-c) c := by
    exact ((continuous_const.mul (hΦ.pow k)).mul hc).intervalIntegrable _ _
  have he : ∀ t : ℝ,
      (φ t / Φ t) * (∑ _i : Fin (k + 1), ∏ _j : Fin (k + 1), Φ t) =
        ((k + 1 : ℕ) : ℝ) * Φ t ^ k * φ t := by
    intro t
    simp only [Finset.prod_const, Finset.card_fin, Finset.sum_const_zero,
      Finset.sum_const, nsmul_eq_mul]
    rw [pow_succ]
    field_simp [hne t]
  calc
    (∫ t in -c..c, (φ t / Φ t) * (∑ _i : Fin (k + 1), ∏ _j : Fin (k + 1), Φ t)) =
        ∫ t in -c..c, ((k + 1 : ℕ) : ℝ) * Φ t ^ k * φ t := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact he t
    _ = (Φ c) ^ (k + 1) - (Φ (-c)) ^ (k + 1) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hi
      intro t ht
      have hh := (hd t).pow (k + 1)
      change HasDerivAt (fun x : ℝ => Φ x ^ (k + 1)) _ t at hh
      simpa [mul_comm, mul_left_comm, mul_assoc] using hh