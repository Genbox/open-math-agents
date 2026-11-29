import OMAStatements.S_arxiv_2611_25316

open OMA.S_arxiv_2611_25316

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_25316.main := by
  intro k a n Λ p hk ha
  constructor
  · simp only [Finset.mul_sum]
    exact Finset.sum_comm
  · intro x hx i
    have hn : 0 ≤ n := by rw [← hx]; positivity
    have hi : (a i : ℤ) * (x i : ℤ) ≤ n := by
      rw [← hx]
      apply Finset.single_le_sum (fun j hj => by positivity) (Finset.mem_univ i)
    have ha₁ : (1 : ℤ) ≤ (a i : ℤ) := by exact_mod_cast ha i
    have hx₀ : (0 : ℤ) ≤ (x i : ℤ) := by positivity
    have hbound : (x i : ℤ) ≤ n := by nlinarith
    have hbound2 : (x i : ℤ) ≤ (n.toNat : ℤ) := by simpa [Int.toNat_of_nonneg hn] using hbound
    exact_mod_cast hbound2