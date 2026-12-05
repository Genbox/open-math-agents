import OMAStatements.S_mo_438422

open OMA.S_mo_438422

theorem OMA.solution : type_of% @OMA.S_mo_438422.main := by
  intro x y t hx hy ht
  have hd : 0 < 4*t := by positivity
  have hs : (x-y)^2 < (x+y)^2 := by nlinarith [mul_pos hx hy]
  have he : -(x+y)^2/(4*t) < -(x-y)^2/(4*t) := by
    apply (div_lt_div_iff_of_pos_right hd).2
    linarith
  have he' := Real.exp_lt_exp.mpr he
  have hc : 0 < (Real.sqrt (4*Real.pi*t))⁻¹ := by positivity
  have h := mul_lt_mul_of_pos_left he' hc
  constructor
  · unfold G; linarith
  · unfold G; have : 0 < (Real.sqrt (4*Real.pi*t))⁻¹ * Real.exp (-(x+y)^2/(4*t)) := by positivity
    linarith