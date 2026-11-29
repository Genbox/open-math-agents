import OMAStatements.S_arxiv_2610_23785

open OMA.S_arxiv_2610_23785

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_23785.main := by
  intro X _ _ x α hx hα
  have hp : 0 < ‖x‖ ^ α := Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _
  have h2 : (4 : ℝ) < (2 : ℝ) ^ α := by
    have hh := Real.rpow_lt_rpow_of_exponent_lt (show (1 : ℝ) < 2 by norm_num) hα
    norm_num at hh
    exact hh
  have hn : ‖x+x‖ = 2 * ‖x‖ := by
    rw [show x+x = (2 : ℝ) • x by simp [two_smul], norm_smul]
    norm_num
  simp only [norm_neg, add_sub_cancel_right, sub_self, neg_add_cancel,
    norm_zero, Real.zero_rpow (by linarith : α ≠ 0), add_zero]
  rw [hn, Real.mul_rpow (by norm_num) (norm_nonneg x)]
  nlinarith