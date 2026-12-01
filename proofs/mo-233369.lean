import OMAStatements.S_mo_233369

theorem OMA.solution : type_of% @OMA.S_mo_233369.main := by
  intro n A B h i j rows
  by_contra hij
  have he : (A*B) i i = (A*B) j i := by
    simp only [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k hk
    rw [rows k]
  rw [h] at he
  simpa [Matrix.one_apply, hij, Ne.symm hij] using he