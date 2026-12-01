import OMAStatements.S_mo_220107

theorem OMA.solution : type_of% @OMA.S_mo_220107.main := by
  intro A B C D h0 h1
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl1 : Real.log 2 < 1 := by have h := Real.log_lt_sub_one_of_pos (x := 2) (by norm_num) (by norm_num); linarith
  have hlπ : Real.log 2 < Real.pi := by linarith [Real.pi_gt_three]
  have hs : 0 < Real.sin (Real.log 2) := Real.sin_pos_of_pos_of_lt_pi hl hlπ
  have hu : Complex.exp ((Real.log 2 : ℂ)*Complex.I) ≠ 1 := by
    intro h
    have hm := congrArg Complex.im h
    rw [Complex.exp_ofReal_mul_I_im] at hm
    simp at hm
    linarith
  have hb : (B-D)*(Complex.exp ((Real.log 2 : ℂ)*Complex.I)-1) = 0 := by
    linear_combination h1-h0
  have hBD : B=D := sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_right (sub_ne_zero.mpr hu))
  constructor
  · rw [hBD] at h0
    linear_combination h0
  · exact hBD