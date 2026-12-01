import OMAStatements.S_mo_20727

theorem OMA.solution : type_of% @OMA.S_mo_20727.main := by
  intro n x hn hx
  dsimp only
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs0 : 0 ≤ ∑ i, x i := Finset.sum_nonneg (fun i _ => (hx i).1)
  have hs1 : (∑ i, x i) ≤ (n : ℝ) := by
    simpa using (Finset.sum_le_sum (fun i _ => (hx i).2) :
      (∑ i, x i) ≤ ∑ _i : Fin n, (1 : ℝ))
  have hs2 : (∑ i, (x i) ^ 2) ≤ ∑ i, x i := by
    apply Finset.sum_le_sum
    intro i _
    nlinarith [(hx i).1, (hx i).2]
  have hm0 : 0 ≤ (∑ i, x i) / n := div_nonneg hs0 hn'.le
  have hm1 : (∑ i, x i) / n ≤ 1 := (div_le_one hn').2 hs1
  have hq : (∑ i, (x i) ^ 2) / n ≤ (∑ i, x i) / n :=
    div_le_div_of_nonneg_right hs2 hn'.le
  exact ⟨hm0, hm1, by nlinarith [hq]⟩