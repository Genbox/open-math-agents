import OMAStatements.S_mo_237784

theorem OMA.solution : type_of% @OMA.S_mo_237784.main := by
  intro n m x
  have h : ∀ i j, m i * m j * (x i - x j) ^ 2 =
      (m i * x i ^ 2) * m j + m i * (m j * x j ^ 2) - 2 * (m i * x i) * (m j * x j) := by
    intro i j
    ring
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have hc : (∑ i, 2 * (m i * x i)) = 2 * (∑ i, m i * x i) := by rw [Finset.mul_sum]
  rw [hc]
  ring