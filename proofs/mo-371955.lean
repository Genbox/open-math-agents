import OMAStatements.S_mo_371955
open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_371955.main := by
  dsimp
  let f : ℝ → ℝ := Set.indicator (Iic 1) (fun _ => 1)
  have hF : ∀ t ≥ 1, (∫ s in (0:ℝ)..t, f s) = 1 := by
    intro t ht
    change (∫ s in (0:ℝ)..t, (Iic 1).indicator (fun _ => (1:ℝ)) s) = 1
    have hh := intervalIntegral.integral_indicator (f := fun _ : ℝ => (1:ℝ))
      (μ := volume) (a₁ := 0) (a₂ := 1) (a₃ := t) ⟨by norm_num, ht⟩
    norm_num at hh
    exact hh
  have hI : (∫ t in (0:ℝ)..1, t*(f t)^2) = 1/2 := by
    calc
      _ = ∫ t in (0:ℝ)..1, t := by
        apply intervalIntegral.integral_congr
        intro t ht
        have ht1 : t ≤ 1 := by
          rw [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)] at ht
          exact ht.2
        simp [f, ht1]
      _ = 1/2 := by norm_num
  refine ⟨hF, hI, ?_⟩
  intro h
  apply not_integrableOn_Ioi_inv (a := (1:ℝ))
  apply h.congr_fun ?_ measurableSet_Ioi
  intro t ht
  have ht1 : 1 < t := ht
  change t*((∫ s in (0:ℝ)..t, f s)/t)^2 = t⁻¹
  rw [hF t ht1.le]
  have ht0 : t ≠ 0 := by linarith
  field_simp