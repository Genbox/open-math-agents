import OMAStatements.S_mo_354045

open OMA.S_mo_354045

theorem OMA.solution : type_of% @OMA.S_mo_354045.main := by
  intro n
  constructor
  · intro v i hi
    simp [trunc, hi]
  · let v : ℕ → ℝ := fun i => if i = n+1 then 1 else 0
    refine ⟨v, ?_, ?_⟩
    · intro h
      have hi := congrFun h (n+1)
      simp [v] at hi
    · funext i
      by_cases hi : i ≤ n
      · have hne : i ≠ n+1 := by omega
        simp [trunc, hi, v, hne]
      · simp [trunc, hi]