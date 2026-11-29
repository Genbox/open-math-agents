import OMAStatements.S_mo_116687

theorem OMA.solution : type_of% @OMA.S_mo_116687.main := by
  intro p _ a b
  by_cases h : a=b
  · subst b
    have he : (Finset.univ.filter fun x : ZMod p => a-x=0) = {a} := by
      ext x
      simp [sub_eq_zero, eq_comm]
    simp [he]
  · have he : (Finset.univ.filter fun x : ZMod p => a-x=0 ∧ b-x=0) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, sub_eq_zero]
      rintro ⟨h₁, h₂⟩
      exact h (h₁.trans h₂.symm)
    simp [h, he]