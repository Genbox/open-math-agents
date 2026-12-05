import OMAStatements.S_mo_342501
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_342501.main := by
  intro E inst1 inst2 f hf
  obtain ⟨v,hv⟩ := hf 1
  let g : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  refine ⟨g, ?_, g.uniformContinuous⟩
  intro x
  simp [g, hv]