import OMAStatements.S_mo_152938

open MeasureTheory Set
open scoped ENNReal
open OMA.S_mo_152938

theorem OMA.solution : type_of% @OMA.S_mo_152938.main := by
  refine ⟨fun y => y⁻¹, ?_, ?_, ?_, ?_⟩
  · exact (contDiffOn_inv ℝ).mono (fun y hy => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; exact hy.1.ne')
  · simp
  · intro H hH x hx
    refine ⟨min (x / 2) (H * x / 8), lt_min (by linarith [hx.1]) (by have := hx.1; positivity), ?_⟩
    intro r hr hrδ
    have hrx : r < x / 2 := lt_of_lt_of_le hrδ (min_le_left _ _)
    have hrH : r < H * x / 8 := lt_of_lt_of_le hrδ (min_le_right _ _)
    have hx0 : 0 < x := hx.1
    have hbound : ∀ y ∈ Metric.ball x r ∩ Set.Ioo (0:ℝ) 1, ENNReal.ofReal ‖y⁻¹‖ ≤ ENNReal.ofReal (2 / x) := by
      intro y hy
      apply ENNReal.ofReal_le_ofReal
      have hyb := hy.1
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hyb
      have hy0 : x / 2 < y := by linarith [hyb.1]
      have hypos : 0 < y := by linarith
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hypos)]
      rw [inv_eq_one_div, div_le_div_iff₀ hypos hx0]
      linarith
    calc (∫⁻ y in Metric.ball x r ∩ Set.Ioo (0:ℝ) 1, ENNReal.ofReal ‖y⁻¹‖)
        ≤ ∫⁻ y in Metric.ball x r ∩ Set.Ioo (0:ℝ) 1, ENNReal.ofReal (2 / x) :=
          MeasureTheory.setLIntegral_mono measurable_const hbound
      _ = ENNReal.ofReal (2 / x) * MeasureTheory.volume (Metric.ball x r ∩ Set.Ioo (0:ℝ) 1) :=
          MeasureTheory.setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (2 / x) * ENNReal.ofReal (2 * r) := by
          gcongr
          calc MeasureTheory.volume (Metric.ball x r ∩ Set.Ioo (0:ℝ) 1)
              ≤ MeasureTheory.volume (Metric.ball x r) := MeasureTheory.measure_mono Set.inter_subset_left
            _ = ENNReal.ofReal (2 * r) := by rw [Real.volume_ball]
      _ = ENNReal.ofReal (2 / x * (2 * r)) := (ENNReal.ofReal_mul (by positivity)).symm
      _ < ENNReal.ofReal H := by
          rw [ENNReal.ofReal_lt_ofReal_iff hH]
          rw [div_mul_eq_mul_div, div_lt_iff₀ hx0]
          nlinarith
  · by_contra hfin
    have hint : MeasureTheory.IntegrableOn (fun y : ℝ => y⁻¹) (Set.Ioo (0:ℝ) 1) := by
      refine ⟨?_, ?_⟩
      · exact (measurable_inv.aestronglyMeasurable)
      · unfold MeasureTheory.HasFiniteIntegral
        have : (∫⁻ y in Set.Ioo (0:ℝ) 1, ‖y⁻¹‖ₑ) = ∫⁻ y in Set.Ioo (0:ℝ) 1, ENNReal.ofReal ‖y⁻¹‖ := by
          congr 1; funext y; exact (ofReal_norm _).symm
        rw [this]
        exact lt_top_iff_ne_top.mpr hfin
    have h2 : IntervalIntegrable (fun y : ℝ => y⁻¹) MeasureTheory.volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hint
    rw [intervalIntegrable_inv_iff] at h2
    rcases h2 with h | h
    · exact zero_ne_one h
    · exact h (by simp)

