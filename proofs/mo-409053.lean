import OMAStatements.S_mo_409053
import Mathlib

open OMA.S_mo_409053

theorem OMA.solution : type_of% @OMA.S_mo_409053.main := by
  intro K inst charzero a0 a1 a2 a3 a4 a5
  simp [Matrix.det_fin_three]
  <;> field_simp
  <;> ring