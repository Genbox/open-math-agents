import OMAStatements.S_mo_187460
import Mathlib

open scoped Interval

theorem OMA.solution : type_of% @OMA.S_mo_187460.main := by
  intro L C hL
  constructor
  · ring
  · intro h
    simp at h
    nlinarith