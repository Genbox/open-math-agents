import OMAStatements.S_mo_239974

theorem OMA.solution : type_of% @OMA.S_mo_239974.main := by
  intro n p hp
  have h : (∏ i, (p i - 1)) =
      ∑ t ∈ (Finset.univ : Finset (Fin n)).powerset,
        (-1 : ℤ) ^ t.card * ∏ i ∈ (Finset.univ : Finset (Fin n)) \ t, p i := by
    simpa using Finset.prod_sub p (fun _ => (1 : ℤ)) Finset.univ
  refine ⟨h.symm, ?_⟩
  rw [← h]
  apply Finset.prod_pos
  intro i _
  have := hp i
  omega