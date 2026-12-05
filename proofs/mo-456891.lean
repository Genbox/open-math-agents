import OMAStatements.S_mo_456891

theorem OMA.solution : type_of% @OMA.S_mo_456891.main := by
  intro G instG instF f
  have h : ∀ x : G, (∑ y : G, f (x+y)) = ∑ z : G, f z := by
    intro x
    exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
  simp_rw [h]
  simp