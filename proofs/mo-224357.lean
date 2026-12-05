import OMAStatements.S_mo_224357

theorem OMA.solution : type_of% @OMA.S_mo_224357.main := by
  intro n a b ha hb σ
  simpa only [smul_eq_mul] using (ha.monovary hb).sum_smul_comp_perm_le_sum_smul (σ := σ)