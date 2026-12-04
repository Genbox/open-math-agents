import OMAStatements.S_mo_239682

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_239682.main := by
  intro r s n hr hn hpos
  have hsum : (∑ j ∈ Finset.range n, r ^ (s+j)) = r^s * ((r^n - 1)/(r-1)) := by
    simp_rw [pow_add]
    rw [← Finset.mul_sum, geom_sum_eq hn]
  rw [hsum, norm_div, norm_mul, norm_pow, hr, one_pow, one_mul, norm_div]
  have ht : ‖r ^ n - 1‖ ≤ 2 := by
    calc
      ‖r ^ n - 1‖ ≤ ‖r ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by simp [norm_pow, hr]; norm_num
  have hden : 0 ≤ ‖r - 1‖ := norm_nonneg _
  have hnreal : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hbound := div_le_div_of_nonneg_right ht hden
  have hbound' := div_le_div_of_nonneg_right hbound hnreal
  simpa [div_div, mul_comm] using hbound'