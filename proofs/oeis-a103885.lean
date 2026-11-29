import OMAStatements.S_oeis_a103885
import Mathlib

open PowerSeries OMA.S_oeis_a103885

theorem OMA.solution : type_of% @OMA.S_oeis_a103885.main := by
  intro G hG n hn hn'
  obtain ⟨g0,g1,g2,g3,g4⟩ := hG
  have b0 : coeff 0 G⁻¹ = 1 := by
    rw [coeff_inv]
    simp [g0]
  have b1 : coeff 1 G⁻¹ = -2 := by
    rw [coeff_inv]
    norm_num [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, g0,g1,b0]
  have b2 : coeff 2 G⁻¹ = -10 := by
    rw [coeff_inv]
    norm_num [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, g0,g1,g2,b0,b1]
  have b3 : coeff 3 G⁻¹ = -86 := by
    rw [coeff_inv]
    norm_num [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, g0,g1,g2,g3,b0,b1,b2]
  have b4 : coeff 4 G⁻¹ = -902 := by
    rw [coeff_inv]
    norm_num [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, g0,g1,g2,g3,g4,b0,b1,b2,b3]
  interval_cases n <;>
    norm_num [OMA.S_oeis_a103885.a, Nat.choose, pow_succ, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, coeff_one, b0,b1,b2,b3,b4]