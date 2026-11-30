import OMAStatements.S_mo_129138

theorem OMA.solution : type_of% @OMA.S_mo_129138.main := by
  constructor
  · intro z hz
    have hs := congrArg (fun a : ℂ => z*a) (tsum_geometric_of_norm_lt_one hz)
    simpa [pow_succ', tsum_mul_left, div_eq_mul_inv] using hs
  · intro z w hz hw h
    have hz1 : 1-z ≠ 0 := by
      intro h1
      have : z=1 := by linear_combination -h1
      subst z
      norm_num at hz
    have hw1 : 1-w ≠ 0 := by
      intro h1
      have : w=1 := by linear_combination -h1
      subst w
      norm_num at hw
    field_simp at h
    linear_combination h