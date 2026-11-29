import OMAStatements.S_mo_333146

open OMA.S_mo_333146

theorem OMA.solution : type_of% @OMA.S_mo_333146.main := by
  intro p k hk
  have hsign : (-1 : ZMod p) ^ (k + 1) = -1 := by
    rw [pow_succ, hk.neg_one_pow]
    simp
  have hprod : (∏ j ∈ Finset.range k, (2 * ((j + 1 : ℕ) : ZMod p) - (-1))) =
      (∏ j ∈ Finset.range k, (2 * ((j + 1 : ℕ) : ZMod p) + 1)) := by
    apply Finset.prod_congr rfl
    intro j hj
    ring
  constructor
  · simp only [f, hprod, hsign]
    ring
  · ring