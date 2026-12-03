import OMAStatements.S_mo_235798

theorem OMA.solution : type_of% @OMA.S_mo_235798.main := by
  intro κ hκ
  constructor
  · rw [one_mul, Cardinal.mul_eq_max_of_aleph0_le_right (by norm_num) hκ]
    have htwo : (2 : Cardinal) ≤ κ := le_trans (by simp) hκ
    exact (max_eq_right htwo).symm
  · norm_num