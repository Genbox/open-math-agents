import OMAStatements.S_arxiv_2605_26160
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_26160.main := by
  intro R _ x ⟨a, h⟩
  refine ⟨1-a*x, ?_, ?_⟩
  · linear_combination -h
  · apply IsUnit.isRegular
    apply isUnit_iff_exists_inv.mpr
    refine ⟨a^2*x+1-a*x, ?_⟩
    linear_combination (-a^2+2*a-1)*h