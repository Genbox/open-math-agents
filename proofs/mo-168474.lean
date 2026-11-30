import OMAStatements.S_mo_168474

theorem OMA.solution : type_of% @OMA.S_mo_168474.main := by
  intro n hn
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by
    intro h
    have hval := congrArg Fin.val h
    dsimp [i₀, i₁] at hval
    omega
  let v : Fin n → ℤ := Pi.single i₀ 1 - Pi.single i₁ 1
  refine ⟨v, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun h i₀
    simp [v, Pi.sub_apply, hne] at h0
  · intro i
    by_cases h0 : i = i₀
    · subst i
      simp [v, Pi.sub_apply, hne]
    · by_cases h1 : i = i₁
      · subst i
        simp [v, Pi.sub_apply, hne, Ne.symm hne]
      · simp [v, Pi.sub_apply, h0, h1]
  · intro i
    simp [v, Pi.sub_apply, Finset.sum_sub_distrib]