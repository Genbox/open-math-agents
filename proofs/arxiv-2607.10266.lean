import OMAStatements.S_arxiv_2607_10266
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_10266.main := by
  intro S inst op assoc law x y
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using law x x⁻¹ y
  · simpa using (law x 1 y).symm
  · simpa using (law x⁻¹ 1 y).symm
  · rw [assoc]
    simpa using (law 1 x y).symm