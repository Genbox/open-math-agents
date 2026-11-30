import OMAStatements.S_mo_164861
open OMA.S_mo_164861

theorem OMA.solution : type_of% @OMA.S_mo_164861.main := by
  intro n θ
  constructor
  · intro i; simp [gram]
  constructor
  · intro i j; simp [gram, Real.cos_sub, mul_comm]
  · intro i j k
    simp [Matrix.det_fin_three, gram, Real.cos_sub, -sub_self]
    ring