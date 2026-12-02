import OMAStatements.S_mo_314439
import Mathlib

open OMA.S_mo_314439

theorem OMA.solution : type_of% @OMA.S_mo_314439.main := by
  intro X d d' A B r p hA hB h
  constructor
  · intro x hx
    change d p x < r / B at hx
    change d' p x < r
    have hx' := (lt_div_iff₀ hB).mp hx
    have hb := (h p x).2
    nlinarith
  · intro x hx
    change d' p x < r at hx
    change d p x < r / A
    have ha := (h p x).1
    apply (lt_div_iff₀ hA).mpr
    nlinarith