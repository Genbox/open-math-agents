import OMAStatements.S_arxiv_2611_33540

open MeasureTheory ProbabilityTheory
open scoped BigOperators unitInterval

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_33540.main := by
  intro N r q z hr _ _
  rw [integral_binomial]
  simp only [smul_eq_mul]
  let term (k : ℕ) : ℝ :=
    (N.choose k : ℝ) * (q : ℝ) ^ k * (1 - (q : ℝ)) ^ (N - k) *
      ((k.choose r : ℝ) * z ^ (k - r))
  change (∑ k ∈ Finset.Iic N, term k) = _
  have hzero : (∑ k ∈ Finset.range r, term k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp [term, Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk)]
  have hic : Finset.Iic N = Finset.range (N + 1) := by
    ext k
    simp only [Finset.mem_Iic, Finset.mem_range]
    omega
  rw [hic, ← Finset.sum_range_add_sum_Ico term (show r ≤ N + 1 by omega),
    hzero, zero_add, Finset.sum_Ico_eq_sum_range, show N + 1 - r = N - r + 1 by omega]
  rw [add_comm (1 - (q : ℝ)), add_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hchoose :
      (N.choose (r + j) : ℝ) * ((r + j).choose r : ℝ) =
        (N.choose r : ℝ) * ((N - r).choose j : ℝ) := by
    exact_mod_cast (show N.choose (r + j) * (r + j).choose r =
        N.choose r * (N - r).choose j by
      simpa using Nat.choose_mul (n := N) (k := r + j) (s := r) (by omega))
  have hshift : r + j - r = j := by omega
  have hexp : N - (r + j) = N - r - j := by omega
  calc
    _ = ((N.choose (r + j) : ℝ) * ((r + j).choose r : ℝ)) *
        ((q : ℝ) ^ r * ((q : ℝ) * z) ^ j * (1 - (q : ℝ)) ^ (N - r - j)) := by
      simp only [term, hshift, hexp, pow_add, mul_pow]
      ring
    _ = _ := by rw [hchoose]; ring