import OMAStatements.S_arxiv_2609_21397
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_21397.main := by
  intro m q hq hm
  have hpos : 0 ≤ m := by omega
  have hprod := mul_nonneg hpos (sub_nonneg.mpr hm)
  nlinarith