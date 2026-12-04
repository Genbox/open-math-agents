import OMAStatements.S_mo_121134
open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_121134.main := by
  intro h
  have hc : Continuous (fun k : ℝ => 1+k) := by fun_prop
  have hprod := h.mul_continuousOn hc.continuousOn
  have heq : EqOn (fun k : ℝ => (1/(1-k^2))*(1+k)) (fun k => -(k-1)⁻¹)
      (uIcc (1/2) (3/2)) := by
    intro k hk
    rw [uIcc_of_le (show (1/2:ℝ) ≤ 3/2 by norm_num)] at hk
    have hkbound : (1/2 : ℝ) ≤ k := hk.1
    by_cases h1 : k = 1
    · simp [h1]
    · have hp : 1+k ≠ 0 := by linarith
      have hd : 1-k^2 ≠ 0 := by
        intro hh
        have hz : (k-1)*(k+1) = 0 := by nlinarith
        rcases mul_eq_zero.mp hz with hh1 | hh2
        · apply h1; linarith
        · linarith
      field_simp
      <;> ring
  have hneg := (intervalIntegrable_congr (heq.mono uIoc_subset_uIcc)).mp hprod
  have hinv : IntervalIntegrable (fun k : ℝ => (k-1)⁻¹) volume (1/2) (3/2) := by
    have hh := hneg.neg
    have hfun : -(fun k : ℝ => -(k-1)⁻¹) = (fun k : ℝ => (k-1)⁻¹) := by funext k; simp
    rw [hfun] at hh
    exact hh
  have hn := intervalIntegrable_sub_inv_iff.mp hinv
  norm_num [uIcc_of_le (show (1/2:ℝ) ≤ 3/2 by norm_num)] at hn