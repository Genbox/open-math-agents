import OMAStatements.S_mo_172159

theorem OMA.solution : type_of% @OMA.S_mo_172159.main := by
  intro n E a b hcard hcorrect
  have hne : E ≠ Finset.univ := by
    intro h
    subst E
    simp at hcard
  have hex : ∃ i : Fin n, i ∉ E := by
    by_contra h
    push_neg at h
    apply hne
    exact Finset.eq_univ_iff_forall.mpr h
  obtain ⟨i,hi⟩ := hex
  exact ⟨i,hi,hcorrect i hi⟩