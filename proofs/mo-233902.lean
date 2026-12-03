import OMAStatements.S_mo_233902

theorem OMA.solution : type_of% @OMA.S_mo_233902.main := by
  intro x y w v t hxy hw hv
  have htri : y-x ≤ |t-x|+|t-y| := by
    have h := abs_sub (t-x) (t-y)
    have he : (t-x)-(t-y) = y-x := by ring
    rw [he, abs_of_nonneg (sub_nonneg.mpr hxy)] at h
    exact h
  have hm : 0 ≤ min w v := le_min hw hv
  have h1 : 0 ≤ (w-min w v)*|t-x| := mul_nonneg (sub_nonneg.mpr (min_le_left _ _)) (abs_nonneg _)
  have h2 : 0 ≤ (v-min w v)*|t-y| := mul_nonneg (sub_nonneg.mpr (min_le_right _ _)) (abs_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left htri hm
  constructor
  · nlinarith
  constructor
  · intro h
    rw [min_eq_right h]
    simp [abs_of_nonpos (sub_nonpos.mpr hxy)]
  · intro h
    rw [min_eq_left h]
    simp [abs_of_nonneg (sub_nonneg.mpr hxy)]