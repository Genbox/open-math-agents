import OMAStatements.S_mo_162254
open OMA.S_mo_162254

theorem OMA.solution : type_of% @OMA.S_mo_162254.main := by
  simp only [Fin.sum_univ_two]
  norm_num [jumpX, jumpK₁, jumpK₂, terminalV₁, terminalV₂, Fin.forall_fin_two]