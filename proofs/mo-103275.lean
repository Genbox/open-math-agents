import OMAStatements.S_mo_103275
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_103275.main := by
  intro w hw
  refine ⟨by simp [OMA.S_mo_103275.solution], fun t ht => ?_⟩
  unfold OMA.S_mo_103275.solution
  apply mul_pos (Real.exp_pos _)
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
  · exact (by fun_prop : Continuous fun s : ℝ => Real.exp (-w s + s / 2)).intervalIntegrable _ _
  · intro x _; exact Real.exp_pos _
  · exact ht
