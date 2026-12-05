import OMAStatements.S_mo_299405
import Mathlib

open OMA.S_mo_299405

theorem OMA.solution : type_of% @OMA.S_mo_299405.main := by
  intro n x
  have hs : Real.sqrt (2*Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
  have hp (z : ℝ) : Real.log (density z) = -z^2/2 - Real.log (Real.sqrt (2*Real.pi)) := by
    rw [density, Real.log_div (Real.exp_ne_zero _) hs, Real.log_exp]
  simp_rw [hp]
  simp [Finset.sum_sub_distrib, ← Finset.sum_div]
  ring