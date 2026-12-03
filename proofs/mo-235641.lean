import OMAStatements.S_mo_235641

theorem OMA.solution : type_of% @OMA.S_mo_235641.main := by
  intro I J K instI instJ instK p q A C B h k
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.sum_mul, ← Finset.sum_mul, h j]