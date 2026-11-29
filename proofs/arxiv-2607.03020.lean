import OMAStatements.S_arxiv_2607_03020
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_03020.main := by
  intro G inst K kn l r h
  simp only [List.prod_append] at *
  have hc := kn.conj_mem (l.prod*r.prod) h l.prod⁻¹
  simpa [mul_assoc] using hc