import OMAStatements.S_mo_223840

 theorem OMA.solution : type_of% @OMA.S_mo_223840.main := by
  intro n N ha
  let M : Fin n → Matrix (Fin n) (Fin n) ℤ := fun i row col => N i col row
  change ∀ i j, M i * M j = ∑ k, N i j k • M k
  intro i j
  ext m l
  change (M i * M j) m l = (∑ k, N i j k • M k) m l
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  change (∑ k, N i k m * N j l k) = ∑ k, N i j k * N k l m
  rw [ha i j l m]
  apply Finset.sum_congr rfl
  intro k hk
  ring