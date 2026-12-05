import OMAStatements.S_mo_138630
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_138630.main := by
  intro u p x hu hv
  have hu0 : u ≠ 0 := ne_of_gt hu
  have hv0 : 1-u ≠ 0 := by linarith
  constructor <;> field_simp <;> ring