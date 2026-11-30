import OMAStatements.S_mo_156318
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_156318.main := by
  intro a ha
  refine ⟨Real.sqrt a, -Real.sqrt a, ?_, ?_⟩
  · ring
  · intro u v
    calc
      ((u*Real.sqrt a)*(v*Real.sqrt a)+(u*(-Real.sqrt a))*(v*(-Real.sqrt a)))/2 =
          u*v*(Real.sqrt a)^2 := by ring
      _ = a*u*v := by rw [Real.sq_sqrt ha]; ring