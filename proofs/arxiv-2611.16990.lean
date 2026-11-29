import OMAStatements.S_arxiv_2611_16990

open OMA.S_arxiv_2611_16990

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_16990.main := by
  have hstrict : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1/4 → P y < P x := by
    intro x y hx hxy hy
    have hy0 : 0 ≤ y := by linarith
    have hx4 : x ≤ 1/4 := by linarith
    have hxx : x^2 ≤ 1/16 := by nlinarith [sq_nonneg (x-1/4)]
    have hyy : y^2 ≤ 1/16 := by nlinarith [sq_nonneg (y-1/4)]
    have hxy2 : x*y ≤ 1/16 := by nlinarith [sq_nonneg (x-y)]
    have hcubic : 0 ≤ y^3+y^2*x+y*x^2+x^3 := by positivity
    have hcoef : -1585-336*(y+x)+1008*(y^2+y*x+x^2)-512*(y^3+y^2*x+y*x^2+x^3) < 0 := by nlinarith
    have hprod := mul_neg_of_pos_of_neg (sub_pos.mpr hxy) hcoef
    unfold P
    nlinarith
  have hc : Continuous P := by unfold P; fun_prop
  have hm : (0:ℝ) ∈ Set.Icc (P (1/4)) (P 0) := by norm_num [P]
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1/4) hc.continuousOn hm
  have hu0 : 0 < u := by
    have hne : u ≠ 0 := by intro h; subst u; norm_num [P] at he
    exact lt_of_le_of_ne hu.1 (Ne.symm hne)
  have hu4 : u < 1/4 := by
    have hne : u ≠ 1/4 := by intro h; subst u; norm_num [P] at he
    exact lt_of_le_of_ne hu.2 hne
  refine ⟨u, ⟨⟨hu0,hu4⟩, he⟩, ?_⟩
  intro v ⟨hv,hv0⟩
  rcases lt_trichotomy v u with h | h | h
  · have := hstrict v u (le_of_lt hv.1) h (le_of_lt hu4)
    linarith
  · exact h
  · have := hstrict u v (le_of_lt hu0) h (le_of_lt hv.2)
    linarith