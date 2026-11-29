import OMAStatements.S_arxiv_2611_34902

namespace OMA.P_arxiv_2611_34902

private lemma square_ne_twice (c d : ℤ) (hc : 0 < c) (hd : 0 < d) :
    c ^ 2 ≠ 2 * d ^ 2 := by
  intro h
  have hR : (c : ℝ) ^ 2 = 2 * (d : ℝ) ^ 2 := by exact_mod_cast h
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hcR : 0 < (c : ℝ) := by exact_mod_cast hc
  have hq : ((c : ℝ) / (d : ℝ)) ^ 2 = 2 := by
    rw [div_pow, hR, mul_div_cancel_right₀ _ (by positivity : (d : ℝ) ^ 2 ≠ 0)]
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < (c : ℝ) / (d : ℝ) := div_pos hcR hdR
  have hprod : (Real.sqrt 2 - (c : ℝ) / (d : ℝ)) *
      (Real.sqrt 2 + (c : ℝ) / (d : ℝ)) = 0 := by
    linear_combination hsq - hq
  have heq := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (by positivity))
  exact irrational_sqrt_two.ne_rational c d heq

end OMA.P_arxiv_2611_34902

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_34902.main := by
  intro c d e hc hd he h
  have hdc : d < c := by
    by_contra! hdc
    have hdd : d ^ 2 ≤ c ^ 2 := by nlinarith [sq_nonneg e]
    have hcd : c ^ 2 ≤ d ^ 2 := by
      exact pow_le_pow_left₀ hc.le hdc 2
    nlinarith [sq_pos_of_pos he]
  have hless : (d ^ 2) * e < (2 * c * e) * d := by
    have hlt : d < 2 * c := by omega
    calc
      d ^ 2 * e = d * (d * e) := by ring
      _ < (2 * c) * (d * e) := mul_lt_mul_of_pos_right hlt (mul_pos hd he)
      _ = 2 * c * e * d := by ring
  refine ⟨by positivity, by positivity, hless.ne, ⟨2 * c ^ 2 - d ^ 2, ?_⟩,
    d ^ 2 * (c ^ 3 - 2 * c * d ^ 2), ?_, ?_⟩
  · linear_combination -4 * c ^ 2 * h
  · intro hz
    have hfactor : (d ^ 2 * c) * (c ^ 2 - 2 * d ^ 2) = 0 := by
      calc
        (d ^ 2 * c) * (c ^ 2 - 2 * d ^ 2) = d ^ 2 * (c ^ 3 - 2 * c * d ^ 2) := by ring
        _ = 0 := hz
    have heq := sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left (by positivity))
    exact OMA.P_arxiv_2611_34902.square_ne_twice c d hc hd heq
  · linear_combination 4 * c ^ 2 * d ^ 6 * h