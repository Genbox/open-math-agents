import OMAStatements.S_mo_434831

theorem OMA.solution : type_of% @OMA.S_mo_434831.main := by
  intro v hv
  constructor
  · obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j : Fin 3 => |v j|) ⟨0, Finset.mem_univ _⟩
    by_cases h : 0 ≤ v i
    · refine ⟨i, 1, Or.inl rfl, ?_, ?_, ?_⟩
      · simpa using h
      · simpa [abs_of_nonneg h] using hv i
      · intro j
        simpa [abs_of_nonneg h] using hi j (Finset.mem_univ j)
    · have hn : v i ≤ 0 := le_of_not_ge h
      refine ⟨i, -1, Or.inr rfl, ?_, ?_, ?_⟩
      · simpa using neg_nonneg.mpr hn
      · simpa [abs_of_nonpos hn] using hv i
      · intro j
        simpa [abs_of_nonpos hn] using hi j (Finset.mem_univ j)
  · intro i j hi hj
    by_contra h
    exact (lt_asymm (hi j (Ne.symm h))) (hj i h)