import OMAStatements.S_opg_edge_unfolding_convex_polyhedra

open OMA.S_opg_edge_unfolding_convex_polyhedra

theorem OMA.solution : type_of% @OMA.S_opg_edge_unfolding_convex_polyhedra.main := by
  refine ⟨?_,?_,?_⟩
  · intro i u v s t
    fin_cases i <;> norm_num [face,plane,distance2,distance3] <;> ring
  · intro t
    norm_num [shares,face,plane]
  · intro i j hij u v s t hu hv hs ht h
    obtain ⟨hu₀,hu₁⟩ := hu
    obtain ⟨hv₀,hv₁⟩ := hv
    obtain ⟨hs₀,hs₁⟩ := hs
    obtain ⟨ht₀,ht₁⟩ := ht
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    fin_cases i <;> fin_cases j
    all_goals (try exact hij rfl)
    all_goals (try simp [plane] at h₁ h₂)
    all_goals linarith