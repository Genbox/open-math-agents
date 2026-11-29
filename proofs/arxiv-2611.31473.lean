import OMAStatements.S_arxiv_2611_31473
import Mathlib

open OMA.S_arxiv_2611_31473

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_31473.main := by
  intro K m n _ _ _ X u v
  constructor
  · let A := Matrix.fromCols X (column u)
    let B := Matrix.fromCols (X + Matrix.vecMulVec u v) (column u)
    change B.rank = A.rank
    rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
    have hcol (j : n) : B.col (.inl j) = A.col (.inl j) + v j • u := by
      funext i
      change X i j + u i * v j = X i j + v j * u i
      rw [mul_comm (u i)]
    have hsame (k : Fin 1) : B.col (.inr k) = A.col (.inr k) := rfl
    have hA (j : n ⊕ Fin 1) : A.col j ∈ Submodule.span K (Set.range A.col) :=
      Submodule.subset_span ⟨j, rfl⟩
    have hB (j : n ⊕ Fin 1) : B.col j ∈ Submodule.span K (Set.range B.col) :=
      Submodule.subset_span ⟨j, rfl⟩
    have huA : u ∈ Submodule.span K (Set.range A.col) := hA (.inr 0)
    have huB : u ∈ Submodule.span K (Set.range B.col) := hB (.inr 0)
    have hspan : Submodule.span K (Set.range B.col) = Submodule.span K (Set.range A.col) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        cases j with
        | inl j =>
          rw [hcol]
          exact Submodule.add_mem _ (hA (.inl j)) (Submodule.smul_mem _ _ huA)
        | inr k =>
          rw [hsame]
          exact hA (.inr k)
      · rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        cases j with
        | inl j =>
          rw [show A.col (.inl j) = B.col (.inl j) - v j • u by rw [hcol, add_sub_cancel_right]]
          exact Submodule.sub_mem _ (hB (.inl j)) (Submodule.smul_mem _ _ huB)
        | inr k =>
          rw [← hsame]
          exact hB (.inr k)
    rw [hspan]
  · rw [← Matrix.transpose_fromCols, Matrix.rank_transpose]