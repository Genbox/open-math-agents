import OMAStatements.S_arxiv_2611_33825

open OMA.S_arxiv_2611_33825

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_33825.main := by
  classical
  intro m e M t hm ht htm he
  let S : Finset (Fin m) := Finset.univ.filter fun i => t ≤ e i
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hMt : 0 < M - t := sub_pos.mpr htm
  have hsum : (∑ i, e i) ≤ (m - S.card : ℕ) * t + (S.card : ℝ) * M := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m)))
      (f := e) (g := fun i => if i ∈ S then M else t) (by
        intro i hi
        by_cases h : i ∈ S
        · simp only [h, if_true]; exact (he i).2
        · simp only [h, if_false]
          have : ¬ t ≤ e i := by simpa [S] using h
          exact le_of_lt (lt_of_not_ge this))
    calc
      (∑ i, e i) ≤ ∑ i, if i ∈ S then M else t := h
      _ = (m - S.card : ℕ) * t + (S.card : ℝ) * M := by
        simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
        simp [Finset.filter_mem_eq_inter, Finset.filter_notMem_eq_sdiff, Finset.card_sdiff, add_comm]
  have hcard : S.card ≤ m := by simpa using Finset.card_le_univ S
  have hd : ((m - S.card : ℕ) : ℝ) = m - S.card := by
    exact Nat.cast_sub hcard
  rw [hd] at hsum
  have hbound : ((∑ i, e i) / m - t) / (M - t) ≤ (S.card : ℝ) / m := by
    apply (div_le_iff₀ hMt).2
    have h := (div_le_div_iff_of_pos_right hm').2 hsum
    field_simp at h ⊢
    nlinarith
  apply max_le
  · exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hm')
  · simpa [countAbove, S] using hbound