import OMAStatements.S_mo_352099

theorem OMA.solution : type_of% @OMA.S_mo_352099.main := by
  intro n
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro i; positivity
  · intro i j hij
    change ({p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = ((i.val : ℝ) + 1) ^ 2}) =
      ({p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = ((j.val : ℝ) + 1) ^ 2}) at hij
    have h : ((i.val : ℝ) + 1, (0 : ℝ)) ∈
        ({p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = ((j.val : ℝ) + 1) ^ 2}) := by
      rw [← hij]
      simp
    simp only [Set.mem_setOf_eq] at h
    have hi : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    have hj : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
    have he : (i.val : ℝ) = j.val := by nlinarith
    apply Fin.ext
    exact_mod_cast he
  · intro i j; simp