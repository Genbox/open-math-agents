import OMAStatements.S_mo_211790

theorem OMA.solution : type_of% @OMA.S_mo_211790.main := by
  intro n w m i₀ hm hi hw
  classical
  constructor
  · intro x hx hnorm
    have hs : 0 ≤ ∑ i, x i := Finset.sum_nonneg (fun i _ => hx i)
    have hsq := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := x) (fun i _ => hx i)
    have hone : 1 ≤ ∑ i, x i := by nlinarith
    calc
      m = m * 1 := by ring
      _ ≤ m * (∑ i, x i) := mul_le_mul_of_nonneg_left hone hm
      _ = ∑ i, m * x i := Finset.mul_sum _ _ _
      _ ≤ ∑ i, w i * x i := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hw i) (hx i))
  · refine ⟨fun i => if i = i₀ then 1 else 0, ?_, ?_, ?_⟩
    · intro i
      dsimp
      split_ifs <;> norm_num
    · simp
    · simpa using hi