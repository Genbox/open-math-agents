import OMAStatements.S_arxiv_2611_29640

open OMA.S_arxiv_2611_29640

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_29640.main := by
  classical
  intro n c s C hc i
  have hs : totalClaims c s = (∑ j, c j) - ∑ j, s j := by
    simp [totalClaims, claims, Finset.sum_sub_distrib]
  by_cases h : totalClaims c s = 0
  · have hi : claims c s i = 0 := by
      have hle : claims c s i ≤ totalClaims c s := by
        unfold totalClaims
        exact Finset.single_le_sum (fun j hj => hc j) (Finset.mem_univ i)
      linarith [hc i]
    simp only [bankruptcyCost, scrb, hi, zero_div, zero_mul, sub_zero, add_zero]
    unfold claims at hi
    linarith
  · unfold bankruptcyCost scrb estate nonseparable
    field_simp
    rw [hs]
    unfold claims
    ring