import OMAStatements.S_mo_450065
open Set

theorem OMA.solution : type_of% @OMA.S_mo_450065.main := by
  dsimp
  constructor
  · norm_num
  constructor
  · norm_num
  · intro t ht
    have hm : max (t-1) 0 = 0 := max_eq_right (by linarith [ht.2])
    simp only [hm, mul_zero, sub_zero]
    constructor
    · norm_num
    · have h := ((hasDerivAt_id t).const_mul (9/4:ℝ)).neg.const_add (1/2:ℝ)
      have hf : (fun x : ℝ => 1/2 + -(9/4*x)) = (fun x => 1/2 - 9/4*x) := by funext x; ring
      simp only [id_eq, mul_one, Pi.neg_apply] at h
      rw [hf] at h
      have he : (1/2:ℝ)*(1-1/2)*(-9) = -(9/4:ℝ) := by norm_num
      rw [he]
      exact h