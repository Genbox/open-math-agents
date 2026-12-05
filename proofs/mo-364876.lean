import OMAStatements.S_mo_364876

theorem OMA.solution : type_of% @OMA.S_mo_364876.main := by
  intro Ω _ _ p X t hp hX ht
  classical
  calc
    t * (∑ i ∈ Finset.univ.filter (fun i => t ≤ X i), p i) =
        ∑ i ∈ Finset.univ.filter (fun i => t ≤ X i), p i * t := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intros; ring
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i => t ≤ X i), p i * X i := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hi).2 (hp i)
    _ ≤ ∑ i, p i * X i := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (by intro i hi hn; exact mul_nonneg (hp i) (hX i))