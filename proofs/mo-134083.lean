import OMAStatements.S_mo_134083

theorem OMA.solution : type_of% @OMA.S_mo_134083.main := by
  intro a b dx dy hb hba
  have hs : b^2 ≤ a^2 := by nlinarith
  have hx := mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg dx)
  have hy := mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg dy)
  constructor <;> nlinarith