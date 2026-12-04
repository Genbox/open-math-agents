import OMAStatements.S_mo_236813

theorem OMA.solution : type_of% @OMA.S_mo_236813.main := by
  intro n ε hn hε
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hE : (n : ℝ) * ε ≠ 0 := ne_of_gt (mul_pos hnpos hε)
  have hder : ∀ x : ℝ, x ≠ 0 →
      deriv (fun E : ℝ => ((n : ℝ) - 1) * Real.log E - E) x = ((n : ℝ) - 1) / x - 1 := by
    intro x hx
    simp [deriv_sub, deriv_const_mul, Real.deriv_log, hx, div_eq_mul_inv]
  have hd : deriv (deriv (fun E : ℝ => ((n : ℝ) - 1) * Real.log E - E)) ((n : ℝ) * ε) =
      -((n : ℝ) - 1) / (((n : ℝ) * ε) ^ 2) := by
    have heq : (deriv (fun E : ℝ => ((n : ℝ) - 1) * Real.log E - E)) =ᶠ[nhds ((n : ℝ) * ε)]
        (fun x : ℝ => ((n : ℝ) - 1) / x - 1) := by
      filter_upwards [eventually_ne_nhds hE] with x hx
      exact hder x hx
    rw [Filter.EventuallyEq.deriv_eq heq]
    simp [deriv_sub, deriv_const_div, hE]
  constructor
  · exact hd
  · rw [hd, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hn')) (sq_nonneg _))]
    have hp : 0 < ((n : ℝ) * ε) ^ 2 := sq_pos_of_pos (mul_pos hnpos hε)
    have hp2 : 0 < (n : ℝ) * ε ^ 2 := mul_pos hnpos (sq_pos_of_pos hε)
    rw [neg_div, neg_neg, div_le_div_iff₀ hp hp2]
    nlinarith [sq_nonneg ε]