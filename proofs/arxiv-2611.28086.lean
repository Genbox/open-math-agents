import OMAStatements.S_arxiv_2611_28086

open OMA.S_arxiv_2611_28086

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_28086.main := by
  intro n P Q lam _ _ hlam _ _ hnil
  let S := generated P Q
  let D := (P - Q)^2
  let Y := lam • (1 : Mat n) - D
  have hP : P ∈ S := NonUnitalAlgebra.subset_adjoin ℂ (by simp)
  have hQ : Q ∈ S := NonUnitalAlgebra.subset_adjoin ℂ (by simp)
  have hD : D ∈ S := by
    dsimp only [D]
    rw [pow_two]
    exact mul_mem (sub_mem hP hQ) (sub_mem hP hQ)
  have h (k : ℕ) : Y^k - lam^k • (1 : Mat n) ∈ S := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hmem : lam • (Y^k - lam^k • (1 : Mat n)) -
          (Y^k - lam^k • (1 : Mat n))*D - lam^k • D ∈ S :=
        sub_mem (sub_mem (SMulMemClass.smul_mem lam ih) (mul_mem ih hD))
          (SMulMemClass.smul_mem (lam^k) hD)
      convert hmem using 1
      rw [pow_succ Y, pow_succ lam, mul_comm (lam^k) lam]
      change Y^k * (lam • (1 : Mat n) - D) - (lam*lam^k) • (1 : Mat n) = _
      simp only [mul_sub, mul_smul_comm, mul_one, smul_sub, smul_smul, sub_mul,
        smul_mul_assoc, one_mul]
      abel
  obtain ⟨k,hk⟩ := hnil
  have hn := h k
  rw [show Y^k=0 from hk, zero_sub, neg_mem_iff] at hn
  simpa only [smul_smul, inv_mul_cancel₀ (pow_ne_zero k hlam), one_smul] using
    (SMulMemClass.smul_mem (lam^k)⁻¹ hn)