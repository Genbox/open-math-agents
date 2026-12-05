import OMAStatements.S_mo_461736
import Mathlib

open OMA.S_mo_461736

theorem OMA.solution : type_of% @OMA.S_mo_461736.main := by
  intro K inst charzero x y B hy hcurve
  field_simp
  constructor
  · intro h
    linear_combination -3*h - (12*x)*hcurve
  · intro h
    linear_combination -(1/3 : K)*h - (4*x)*hcurve