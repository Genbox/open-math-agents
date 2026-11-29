import OMAStatements.S_arxiv_2611_34794

open OMA.S_arxiv_2611_34794

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_34794.main := by
  classical
  intro k V _ _ G
  let component : (Σ i, V i) → Fin k := Sigma.fst
  have htri : Matrix.BlockTriangular (disjointAdjacency G) component := by
    intro ⟨i, x⟩ ⟨j, y⟩ h
    change j < i at h
    simp [disjointAdjacency, Matrix.blockDiagonal'_apply, ne_of_gt h]
  rw [htri.det_fintype]
  apply Finset.prod_congr rfl
  intro i _
  let e : V i ≃ {v : Σ j, V j // component v = i} :=
    { toFun := fun x => ⟨⟨i, x⟩, rfl⟩
      invFun := fun x => by
        rcases x with ⟨⟨j, y⟩, h⟩
        change j = i at h
        subst j
        exact y
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨j, y⟩, h⟩
        change j = i at h
        subst j
        rfl }
  rw [← Matrix.det_submatrix_equiv_self e]
  congr 1
  ext x y
  change disjointAdjacency G ⟨i, x⟩ ⟨i, y⟩ = _
  simp [disjointAdjacency, Matrix.blockDiagonal'_apply]