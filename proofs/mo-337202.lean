import OMAStatements.S_mo_337202
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_337202.main := by
  intro a b c d h₁ h₂ h₃
  have hid : (-a^2+c^2)*(-b^2+d^2)-(-a*b+c*d)^2 = -(a*d-b*c)^2 := by ring
  rw [h₁,h₂,h₃] at hid
  nlinarith [sq_nonneg (a*d-b*c)]