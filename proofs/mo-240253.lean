import OMAStatements.S_mo_240253
import Mathlib

namespace OMA.S_mo_240253

theorem inv_geom (m : ℕ) (hm : 0 < m) :
    (1 - PowerSeries.X ^ m : PowerSeries ℚ)⁻¹ =
      PowerSeries.mk fun t : ℕ => if m ∣ t then (1 : ℚ) else 0 := by
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp [hm.ne'])]
  ext n
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow']
  simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases h : m ≤ n
  · have key : (m ∣ n - m) ↔ m ∣ n := by
      constructor
      · intro d; have := Nat.dvd_add d (dvd_refl m); rwa [Nat.sub_add_cancel h] at this
      · intro d; exact Nat.dvd_sub d (dvd_refl m)
    have hn : n ≠ 0 := by omega
    simp [h, key, hn]
  · have hn : m ∣ n ↔ n = 0 := by
      constructor
      · intro d; exact Nat.eq_zero_of_dvd_of_lt d (by omega)
      · intro e; simp [e]
    simp [h, hn]

end OMA.S_mo_240253

theorem OMA.solution : type_of% @OMA.S_mo_240253.main := by
  rw [OMA.S_mo_240253.inv_geom 2 (by norm_num), OMA.S_mo_240253.inv_geom 3 (by norm_num), OMA.S_mo_240253.inv_geom 6 (by norm_num)]
  ext t
  simp only [map_sub, map_add, PowerSeries.coeff_mk]
  have h6 : 6 ∣ t ↔ 2 ∣ t ∧ 3 ∣ t := by omega
  by_cases a : 2 ∣ t <;> by_cases b : 3 ∣ t <;> simp [a, b, h6]
