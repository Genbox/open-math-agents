import OMAStatements.S_mo_145028

theorem OMA.solution : type_of% @OMA.S_mo_145028.main := by
  constructor
  · intro x y
    nlinarith [sq_nonneg (x-y)]
  constructor
  · norm_num
  · intro x y hx hy h₁ h₂
    constructor <;> linarith