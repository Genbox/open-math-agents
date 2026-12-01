import OMAStatements.S_mo_239351

theorem OMA.solution : type_of% @OMA.S_mo_239351.main := by
  intro q hq hq1
  have hg : Summable (fun n : ℕ => q^(n+1)) := by
    simpa [pow_succ] using (summable_geometric_of_lt_one hq hq1).mul_right q
  have hc : ∀ n : ℕ, q^((n+1)^2) ≤ q^(n+1) := by
    intro n
    apply pow_le_pow_of_le_one hq (le_of_lt hq1)
    nlinarith
  have hs : Summable (fun n : ℕ => q^((n+1)^2)) :=
    Summable.of_nonneg_of_le (fun n => pow_nonneg hq _) hc hg
  constructor
  · exact hs
  · have ht := hs.tsum_le_tsum hc hg
    have hsum : (∑' n : ℕ, q^(n+1)) = q/(1-q) := by
      simp_rw [pow_succ]
      rw [tsum_mul_right, tsum_geometric_of_lt_one hq hq1]
      ring
    linarith