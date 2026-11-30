import OMAStatements.S_mo_255022
open OMA.S_mo_255022

theorem OMA.solution : type_of% @OMA.S_mo_255022.main := by
  intro p q x y z h1 h2
  constructor
  · have h3 : p+q*y*x-x ≠ 0 := by convert h2 using 1 <;> ring
    simp only [S]
    field_simp
  · ring