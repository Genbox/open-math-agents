import OMAStatements.S_mo_234864
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_234864.main := by
  intro ι κ _ _ p q α hα hp hq hs ht
  have he : (∑ i, ∑ j, Real.rpow (p i*q j) α) =
      (∑ i, Real.rpow (p i) α) * (∑ j, Real.rpow (q j) α) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    exact Real.mul_rpow (hp i) (hq j)
  rw [he, Real.log_mul (ne_of_gt hs) (ne_of_gt ht)]
  exact add_div _ _ _