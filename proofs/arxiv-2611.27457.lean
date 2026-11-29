import OMAStatements.S_arxiv_2611_27457

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_27457.main := by
  intro M _ x X hX
  constructor
  · intro hfix
    have hx : ∀ Y : Set M, Y ⊆ X → (fun t => x*t) '' Y = Y := by
      intro Y hYX
      ext z
      constructor
      · rintro ⟨t, ht, rfl⟩
        change x*t ∈ Y
        rw [hfix t (hYX ht)]
        exact ht
      · intro hz
        exact ⟨z,hz,hfix z (hYX hz)⟩
    constructor
    · rw [hx X (Set.Subset.refl X), Set.union_self]
    · intro Y hY hprod
      have hYX : Y ⊆ X := by
        intro z hz
        rw [←hprod]
        exact Or.inl hz
      rw [hx Y hYX, Set.union_self] at hprod
      exact hprod
  · rintro ⟨hprod,huniq⟩ t ht
    by_contra hn
    let Y : Set M := X \ {x*t}
    have hYt : t ∈ Y := by
      simp only [Y, Set.mem_diff, Set.mem_singleton_iff]
      exact ⟨ht, by intro he; exact hn he.symm⟩
    have hYX : Y ∪ (fun z => x*z) '' Y = X := by
      apply Set.Subset.antisymm
      · intro z hz
        rcases hz with hz | ⟨v,hv,rfl⟩
        · exact hz.1
        · rw [←hprod]
          exact Or.inr ⟨v,hv.1,rfl⟩
      · intro z hz
        by_cases he : z=x*t
        · subst z
          exact Or.inr ⟨t,hYt,rfl⟩
        · exact Or.inl ⟨hz,he⟩
    have hxt : x*t ∈ X := by
      rw [←hprod]
      exact Or.inr ⟨t,ht,rfl⟩
    have hnot : x*t ∉ Y := by simp [Y]
    rw [huniq Y ⟨t,hYt⟩ hYX] at hnot
    exact hnot hxt