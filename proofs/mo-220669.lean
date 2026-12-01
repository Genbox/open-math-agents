import OMAStatements.S_mo_220669
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_220669.main := by
  intro N N' q M h
  constructor
  · exact Nat.mod_mod_of_dvd N h
  · intro he
    calc
      N' % M = (N' % q) % M := (Nat.mod_mod_of_dvd N' h).symm
      _ = (N % q) % M := by rw [he]
      _ = N % M := Nat.mod_mod_of_dvd N h