import OMAStatements.S_mo_143904
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_143904.main := by
  intro q z
  refine tsum_congr (fun n => ?_)
  have h : ∏ k ∈ Finset.Icc 1 n, (1 - q ^ (2 * k)) =
      (∏ k ∈ Finset.Icc 1 n, (1 - q ^ k)) * ∏ k ∈ Finset.Icc 1 n, (1 + q ^ k) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k _
    ring
  rw [h]
