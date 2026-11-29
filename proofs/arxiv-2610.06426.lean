import OMAStatements.S_arxiv_2610_06426

open OMA.S_arxiv_2610_06426

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_06426.main := by
  intro G _ S I hIS
  have zeroq : (0 : G) ∈ quotient S I := by
    intro i hi
    simpa using hIS hi
  have subq : quotient I I ⊆ quotient S I := by
    intro x hx i hi
    exact hIS (hx i hi)
  constructor
  · intro h
    apply Set.Subset.antisymm subq
    intro y hy i hi
    have : i + y ∈ trace S I := ⟨i, hi, y, hy, rfl⟩
    rw [h] at this
    simpa [add_comm] using this
  · intro h
    apply Set.Subset.antisymm
    · rintro x ⟨i, hi, y, hy, rfl⟩
      have hy' : y ∈ quotient I I := h.symm ▸ hy
      simpa [add_comm] using hy' i hi
    · intro x hx
      exact ⟨x, hx, 0, zeroq, by simp⟩