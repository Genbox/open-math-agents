import OMAStatements.S_mo_229755
import Mathlib

open MeasureTheory Set
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_229755.main := by
  intro E _ _ _ t ht μ ν _ _
  letI : MeasurableSpace C(Icc (0 : ℝ) t, E) := borel _
  haveI : BorelSpace C(Icc (0 : ℝ) t, E) := ⟨rfl⟩
  have hf : Measurable (fun ω : C(Icc (0 : ℝ) t, E) => ω ⟨t, ht, le_rfl⟩) :=
    (continuous_eval_const (⟨t, ht, le_rfl⟩ : Icc (0 : ℝ) t)).measurable
  unfold OMA.S_mo_229755.tv
  refine iSup_le fun s => ?_
  refine le_iSup_of_le ⟨_, hf s.2⟩ ?_
  have e1 : (μ.map (fun ω : C(Icc (0 : ℝ) t, E) => ω ⟨t, ht, le_rfl⟩)).real s.1 =
      μ.real ((fun ω : C(Icc (0 : ℝ) t, E) => ω ⟨t, ht, le_rfl⟩) ⁻¹' s.1) := by
    simp [Measure.real, Measure.map_apply hf s.2]
  have e2 : (ν.map (fun ω : C(Icc (0 : ℝ) t, E) => ω ⟨t, ht, le_rfl⟩)).real s.1 =
      ν.real ((fun ω : C(Icc (0 : ℝ) t, E) => ω ⟨t, ht, le_rfl⟩) ⁻¹' s.1) := by
    simp [Measure.real, Measure.map_apply hf s.2]
  rw [e1, e2]
