import OMAStatements.S_arxiv_2611_22780
import Mathlib

open OMA.S_arxiv_2611_22780

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_22780.main := by
  intro α inst l hl
  constructor
  · intro i hi
    exact List.formPerm_apply_getElem l hl i hi
  · intro x hx
    exact List.formPerm_apply_of_notMem hx