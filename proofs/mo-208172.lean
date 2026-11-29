import OMAStatements.S_mo_208172

open OMA.S_mo_208172

namespace OMA.S_mo_208172.Aux

lemma c1 (m : ℕ) : (m.choose 1 : ℚ) = m := by simp

lemma c2 (m : ℕ) : (m.choose 2 : ℚ) = m * (m - 1) / 2 := Nat.cast_choose_two ℚ m

lemma c3 (m : ℕ) : (m.choose 3 : ℚ) = m * (m - 1) * (m - 2) / 6 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.cast_add, ih, c2]; push_cast; ring

lemma c4 (m : ℕ) : (m.choose 4 : ℚ) = m * (m - 1) * (m - 2) * (m - 3) / 24 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.cast_add, ih, c3]; push_cast; ring

end OMA.S_mo_208172.Aux

open OMA.S_mo_208172.Aux

theorem OMA.solution : type_of% @OMA.S_mo_208172.main := by
  intro j hj
  simp only [Finset.mem_Icc] at hj
  obtain ⟨h1, h2⟩ := hj
  interval_cases j
  · refine ⟨1, by simp, by simp, ?_⟩
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp [Finset.prod_range_succ] <;> norm_num
    | succ n hn ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.cast_choose_two, c1]
      simp [Finset.prod_range_succ]
      ring
  · have ev : ∀ x : ℚ, Polynomial.aeval x ((Polynomial.C 3 * Polynomial.X + Polynomial.C 6 : Polynomial ℤ)) = 3*x+6 := by
      intro x; first | (simp [Polynomial.aeval_def, Polynomial.eval₂_ofNat]; done) | (simp [Polynomial.aeval_def, Polynomial.eval₂_ofNat]; ring) | (simp only [Polynomial.aeval_def, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_pow]; simp; ring)
    have hd : ((Polynomial.C 3 * Polynomial.X + Polynomial.C 6 : Polynomial ℤ)).natDegree = 1 := by compute_degree!
    refine ⟨Polynomial.C 3 * Polynomial.X + Polynomial.C 6, by exact hd, ?_, ?_⟩
    · unfold Polynomial.leadingCoeff
      rw [hd]
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
      try decide
    · intro n hn
      rw [ev]
      induction n, hn using Nat.le_induction with
      | base => simp [Finset.prod_range_succ] <;> norm_num
      | succ n hn ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.cast_choose_two, c2]
        simp [Finset.prod_range_succ, Nat.factorial]
        push_cast
        ring
  · have ev : ∀ x : ℚ, Polynomial.aeval x ((Polynomial.C 10 * Polynomial.X ^ 2 + Polynomial.C 15 * Polynomial.X + Polynomial.C 32 : Polynomial ℤ)) = 10*x^2+15*x+32 := by
      intro x; first | (simp [Polynomial.aeval_def, Polynomial.eval₂_ofNat]; done) | (simp [Polynomial.aeval_def, Polynomial.eval₂_ofNat]; ring) | (simp only [Polynomial.aeval_def, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_pow]; simp; ring)
    have hd : ((Polynomial.C 10 * Polynomial.X ^ 2 + Polynomial.C 15 * Polynomial.X + Polynomial.C 32 : Polynomial ℤ)).natDegree = 2 := by compute_degree!
    refine ⟨Polynomial.C 10 * Polynomial.X ^ 2 + Polynomial.C 15 * Polynomial.X + Polynomial.C 32, by exact hd, ?_, ?_⟩
    · unfold Polynomial.leadingCoeff
      rw [hd]
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
      try decide
    · intro n hn
      rw [ev]
      induction n, hn using Nat.le_induction with
      | base => simp [Finset.prod_range_succ] <;> norm_num
      | succ n hn ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.cast_choose_two, c3]
        simp [Finset.prod_range_succ, Nat.factorial]
        push_cast
        ring
  · have ev : ∀ x : ℚ, Polynomial.aeval x ((Polynomial.C 35 * Polynomial.X ^ 3 + Polynomial.C 55 * Polynomial.X + Polynomial.C 390 : Polynomial ℤ)) = 35*x^3+55*x+390 := by
      intro x; first | (simp [Polynomial.aeval_def, Polynomial.eval₂_ofNat]; done) | (simp [Polynomial.aeval_def, Polynomial.eval₂_ofNat]; ring) | (simp only [Polynomial.aeval_def, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_pow]; simp; ring)
    have hd : ((Polynomial.C 35 * Polynomial.X ^ 3 + Polynomial.C 55 * Polynomial.X + Polynomial.C 390 : Polynomial ℤ)).natDegree = 3 := by compute_degree!
    refine ⟨Polynomial.C 35 * Polynomial.X ^ 3 + Polynomial.C 55 * Polynomial.X + Polynomial.C 390, by exact hd, ?_, ?_⟩
    · unfold Polynomial.leadingCoeff
      rw [hd]
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
      try decide
    · intro n hn
      rw [ev]
      induction n, hn using Nat.le_induction with
      | base => simp [Finset.prod_range_succ] <;> norm_num
      | succ n hn ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.cast_choose_two, c4]
        simp [Finset.prod_range_succ, Nat.factorial]
        push_cast
        ring
