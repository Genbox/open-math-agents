import OMAStatements.S_mo_233946

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_233946.main := by
  intro n x c r hr hn
  have hs : (∑ j ∈ Finset.range n, r ^ j) = 0 := by
    rw [geom_sum_eq hn, hr]
    simp
  constructor
  · simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hs, mul_zero, add_zero]
  · simp [Finset.sum_add_distrib]