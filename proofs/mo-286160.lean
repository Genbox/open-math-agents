import OMAStatements.S_mo_286160
import Mathlib

open OMA.S_mo_286160

theorem OMA.solution : type_of% @OMA.S_mo_286160.main := by
  intro h hh
  have hh' := abs_lt.mp hh
  constructor <;> simp only [clip, clipSlope, max_def, min_def] <;> split_ifs <;> linarith