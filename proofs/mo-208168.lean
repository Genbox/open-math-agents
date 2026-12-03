import OMAStatements.S_mo_208168

theorem OMA.solution : type_of% @OMA.S_mo_208168.main := by
  intro n L h hh
  let Φ : Fin (2*n+1) → ℝ → ℝ := fun q t => if q = 0 then t else 0
  let ψ : Fin (2*n+1) → Fin n → ℝ → ℝ := fun _ p => h p
  refine ⟨Φ, ψ, ?_, ?_, ?_⟩
  · intro q
    by_cases hq : q=0
    · simp only [Φ, hq, if_true]
      exact LipschitzWith.id
    · simp only [Φ, hq, if_false]
      exact (LipschitzWith.const (0 : ℝ)).weaken (by norm_num)
  · intro q p
    exact hh p
  · intro x
    simp [Φ, ψ, Finset.sum_ite_eq']