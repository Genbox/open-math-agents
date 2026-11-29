import OMAStatements.S_arxiv_2607_03081
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_03081.main := by
  intro X ai mi
  constructor
  · intro h c
    constructor
    · constructor
      · intro x y he
        have he' := congrArg (fun z : X => z+c) he
        have he'' : x*c = y*c := by simpa [sub_eq_add_neg, add_assoc] using he'
        exact mul_right_cancel he''
      · intro y
        refine ⟨(y+c)*c⁻¹, ?_⟩
        simp [sub_eq_add_neg, add_assoc]
    · intro x y
      rw [h]
      simp [sub_eq_add_neg, add_assoc]
  · intro h x y c
    have he := (h c).2 x y
    have he' := congrArg (fun z : X => z+c) he
    simpa [sub_eq_add_neg, add_assoc] using he'