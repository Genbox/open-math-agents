import OMAStatements.S_mo_300704
import Mathlib

open OMA.S_mo_300704

theorem OMA.solution : type_of% @OMA.S_mo_300704.main := by
  intro A inst x y
  constructor
  · constructor
    · intro h
      exact (Prod.mk.inj h).2.symm
    · intro h
      subst y
      simp
  constructor
  · simp
  · intro a b h
    exact (Prod.mk.inj h).1