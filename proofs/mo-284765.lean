import OMAStatements.S_mo_284765
import Mathlib

open OMA.S_mo_284765

theorem OMA.solution : type_of% @OMA.S_mo_284765.main := by
  intro a b R n ha hb
  have ha' : ‖a^n‖ ≤ R^n := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg a) ha n
  have hb' : ‖b^n‖ ≤ R^n := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg b) hb n
  calc
    ‖a^n+b^n‖ ≤ ‖a^n‖+‖b^n‖ := norm_add_le _ _
    _ ≤ 2*R^n := by linarith