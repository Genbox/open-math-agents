import OMAStatements.S_arxiv_2603_22360

open OMA.S_arxiv_2603_22360

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_22360.main := by
  intro n σ
  have h : (Finset.univ.filter fun i : Fin n => (i.val : ℤ) - (σ i).val = 0) =
      (Finset.univ.filter fun i : Fin n => σ i = i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_eq_zero,
      Int.natCast_inj, Fin.ext_iff]
    exact eq_comm
  simp [Matrix.trace, displacementMatrix, displacementCount, h]