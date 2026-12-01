import OMAStatements.S_mo_215466

theorem OMA.solution : type_of% @OMA.S_mo_215466.main := by
  intro n r s x hs hbound hx
  calc
    (∑ i : Fin n, (x i) ^ 2) ≤ ∑ _i : Fin n, s ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      have habs := abs_nonneg (x i)
      have he := sq_abs (x i)
      nlinarith [hx i]
    _ = (n : ℝ) * s ^ 2 := by simp
    _ ≤ r ^ 2 := hbound