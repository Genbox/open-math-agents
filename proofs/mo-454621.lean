import OMAStatements.S_mo_454621
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_454621.main := by
  dsimp
  have hs : (Real.sqrt 2)^2 = 2 := by norm_num
  have hp : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hl : 1 < Real.sqrt 2 := by nlinarith
  have hu : Real.sqrt 2 < 2 := by nlinarith
  have hd : 2 + (Real.sqrt 2 - 1) ≠ 0 := by linarith
  refine ⟨by linarith, by linarith, ?_, by ring⟩
  apply (eq_div_iff hd).2
  nlinarith