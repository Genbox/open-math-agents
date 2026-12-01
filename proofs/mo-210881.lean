import OMAStatements.S_mo_210881

open OMA.S_mo_210881

theorem OMA.solution : type_of% @OMA.S_mo_210881.main := by
  intro n x hsum
  constructor
  · intro i
    have hi : (x i)^2 ≤ 1 := by
      calc
        (x i)^2 ≤ ∑ j : Fin n, (x j)^2 := by
          exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
        _ = 1 := hsum
    have hnonneg : 0 ≤ |x i| := abs_nonneg _
    nlinarith [sq_abs (x i)]
  · intro r hr hbound
    have hle : (∑ i : Fin n, (x i)^2) ≤ ∑ _i : Fin n, r^2 := by
      apply Finset.sum_le_sum
      intro i hi
      have h := hbound i
      nlinarith [sq_abs (x i), abs_nonneg (x i)]
    simp only [Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
    linarith