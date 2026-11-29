import OMAStatements.S_arxiv_2611_15505

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_15505.main := by
  intro m n d E B y z hz hpos hcert ⟨g, hE, hB⟩
  have hp : 0 < ∑ i, z i * (∑ j, B i j * g j) := by
    apply Finset.sum_pos'
    · intro i hi
      exact mul_nonneg (hz i) (le_of_lt (hB i))
    · obtain ⟨i, hi⟩ := hpos
      exact ⟨i, Finset.mem_univ _, mul_pos hi (hB i)⟩
  have heq : (∑ i, z i * (∑ j, B i j * g j)) =
      ∑ i, y i * (∑ j, E i j * g j) := by
    calc
      _ = ∑ i, ∑ j, (z i * B i j) * g j := by simp [Finset.mul_sum, mul_assoc]
      _ = ∑ j, ∑ i, (z i * B i j) * g j := Finset.sum_comm
      _ = ∑ j, (∑ i, z i * B i j) * g j := by simp [Finset.sum_mul]
      _ = ∑ j, (∑ i, y i * E i j) * g j := by simp_rw [← hcert]
      _ = ∑ j, ∑ i, (y i * E i j) * g j := by simp [Finset.sum_mul]
      _ = ∑ i, ∑ j, (y i * E i j) * g j := Finset.sum_comm
      _ = ∑ i, y i * (∑ j, E i j * g j) := by simp [Finset.mul_sum, mul_assoc]
  have hz : (∑ i, y i * (∑ j, E i j * g j)) = 0 := by simp [hE]
  linarith