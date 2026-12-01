import OMAStatements.S_mo_226014

theorem OMA.solution : type_of% @OMA.S_mo_226014.main := by
  intro n z c
  calc
    (n : ℝ) = ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      have hjp : (0 : ℝ) < j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
      have hjn : (j : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hj).2
      have hr : (1 : ℝ) ≤ (n : ℝ)/(j : ℝ) := (one_le_div hjp).2 hjn
      have hs : (1 : ℝ) ≤ Real.sqrt ((n : ℝ)/(j : ℝ)) := by
        simpa using Real.sqrt_le_sqrt hr
      have hc := Real.one_le_cosh (z * Real.log ((n : ℝ)/(j : ℝ)) - c)
      nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hc)]