import OMAStatements.S_mse_4507749

open OMA.S_mse_4507749
open scoped ENNReal

private theorem tailExp (x : ℝ) :
    (∑' n : ℕ, x^(n+2)/(Nat.factorial (n+2):ℝ)) = Real.exp x-1-x := by
  have h := (Real.summable_pow_div_factorial x).sum_add_tsum_nat_add 2
  have he : (∑' n : ℕ, x^n/(Nat.factorial n:ℝ)) = Real.exp x := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [he] at h
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.factorial_zero,Nat.factorial_one,
    Nat.cast_one,pow_zero,pow_one,div_one,zero_add] at h
  linarith

theorem OMA.solution : type_of% @OMA.S_mse_4507749.main := by
  let f (n k : ℕ) : ℝ :=
    (1/((k:ℝ)+1))^(n+2)/(Nat.factorial (n+2):ℝ)
  have hf (n k : ℕ) : 0 ≤ f n k := by dsimp [f]; positivity
  have hrow (n : ℕ) : Summable (f n) := by
    have h : Summable (fun k : ℕ => 1/(k:ℝ)^(n+2)) :=
      Real.summable_one_div_nat_pow.mpr (by omega)
    have hs := ((summable_nat_add_iff 1).mpr h).div_const (Nat.factorial (n+2):ℝ)
    simpa [f,Nat.cast_add,div_pow] using hs
  have hcol (k : ℕ) : Summable (fun n => f n k) :=
    (summable_nat_add_iff 2).mpr (Real.summable_pow_div_factorial (1/((k:ℝ)+1)))
  calc
    _ = ∑' n : ℕ, ∑' k : ℕ, ENNReal.ofReal (f n k) := by
      congr with n
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => hf n k) (hrow n)]
      congr 1
      unfold zeta f
      rw [tsum_div_const]
      simp_rw [div_pow, one_pow]
    _ = ∑' k : ℕ, ∑' n : ℕ, ENNReal.ofReal (f n k) := ENNReal.tsum_comm
    _ = _ := by
      congr with k
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => hf n k) (hcol k)]
      exact congrArg ENNReal.ofReal (tailExp (1/((k:ℝ)+1)))