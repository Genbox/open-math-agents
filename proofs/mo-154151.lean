import OMAStatements.S_mo_154151

theorem OMA.solution : type_of% @OMA.S_mo_154151.main := by
  intro ε hε P
  have hb : ∀ x y : AddCircle (2 * Real.pi), dist x y ≤ Real.pi := by
    intro x y
    rw [dist_eq_norm]
    have h := AddCircle.norm_le_half_period (2 * Real.pi)
      (show 2 * Real.pi ≠ 0 by positivity) (x := x - y)
    simpa [abs_of_pos (show 0 < 2 * Real.pi by positivity)] using h
  constructor
  · intro h
    have h0 : (0 : AddCircle (2 * Real.pi)) ∈ ⋃ p ∈ P, Metric.ball p ε := by
      rw [h]
      trivial
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp h0
    obtain ⟨hpP, _⟩ := Set.mem_iUnion.mp hp
    exact ⟨p, hpP⟩
  · rintro ⟨p, hp⟩
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨p, hp, lt_of_le_of_lt (hb x p) hε⟩