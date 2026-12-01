import OMAStatements.S_mo_231062

theorem OMA.solution : type_of% @OMA.S_mo_231062.main := by
  intro a b ha hab
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  rw [div_le_iff₀ ha, div_le_div_iff₀ hs hb]
  have hsq : (a * Real.sqrt 2)^2 = 2*a^2 := by rw [mul_pow, hs2]; ring
  constructor <;> intro h
  · by_contra hn
    have hp : 0 < b - a * Real.sqrt 2 := by linarith
    have hq : 0 < b + a * Real.sqrt 2 := by positivity
    have := mul_pos hp hq
    nlinarith
  · have hp : 0 ≤ a * Real.sqrt 2 - b := by nlinarith
    have hq : 0 ≤ a * Real.sqrt 2 + b := by positivity
    have := mul_nonneg hp hq
    nlinarith