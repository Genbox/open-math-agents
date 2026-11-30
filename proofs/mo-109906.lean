import OMAStatements.S_mo_109906

theorem OMA.solution : type_of% @OMA.S_mo_109906.main := by
  classical
  intro p hp
  by_cases hp0 : p = 0
  · subst p
    exact ⟨1, by norm_num, by simp⟩
  · have hpos : ∀ z ∈ p.roots.toFinset, 0 < ‖p.derivative.eval z‖ := by
      intro z hz
      have hz' : p.IsRoot z := (Polynomial.mem_roots hp0).mp (Multiset.mem_toFinset.mp hz)
      apply norm_pos_iff.mpr
      exact hp.aeval_derivative_ne_zero (by simpa [Polynomial.IsRoot] using hz')
    let S : Set ℂ := ↑p.roots.toFinset
    have hfin : S.Finite := Finset.finite_toSet _
    by_cases hn : S.Nonempty
    · obtain ⟨z,hz,hmin⟩ := Set.exists_min_image S (fun z => ‖p.derivative.eval z‖) hfin hn
      exact ⟨‖p.derivative.eval z‖, hpos z hz, hmin⟩
    · refine ⟨1, by norm_num, ?_⟩
      intro z hz
      exact (hn ⟨z,hz⟩).elim