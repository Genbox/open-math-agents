import OMAStatements.S_mo_233094

theorem OMA.solution : type_of% @OMA.S_mo_233094.main := by
  intro V _ _ R x y f g hx hy hf hg hs ha
  rw [hf, hs, hg] at ha
  simpa only [inner_smul_left, inner_smul_right, inner_neg_right, neg_neg, hx, hy, mul_one, smul_eq_mul, star_trivial, starRingEnd_apply] using ha