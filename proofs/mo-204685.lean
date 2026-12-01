import OMAStatements.S_mo_204685
open OMA.S_mo_204685

theorem OMA.solution : type_of% @OMA.S_mo_204685.main := by
  constructor
  · intro g h
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cocycle]
  · rintro ⟨f, hf⟩
    have h₁ := congrFun (congrFun (congrFun (congrFun (hf (1,0) (0,1)) 0) 0) 1) 1
    have h₂ := congrFun (congrFun (congrFun (congrFun (hf (0,1) (1,0)) 0) 0) 1) 1
    simp [cup, cocycle] at h₁ h₂
    linarith