import OMAStatements.S_mo_378279

open OMA.S_mo_378279

theorem OMA.solution : type_of% @OMA.S_mo_378279.main := by
  intro x hx
  refine ⟨?_, ?_, ?_⟩
  · simp [E]
  · exact Nat.le_sqrt.mpr (by simpa using hx)
  · intro q
    unfold E
    apply mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    apply Finset.sum_nonneg
    intro a ha
    split_ifs with h
    · apply Finset.sum_nonneg
      intro b hb
      split_ifs with h'
      · positivity
      · positivity
    · positivity