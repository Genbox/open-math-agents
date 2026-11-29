import OMAStatements.S_arxiv_2609_14064
import Mathlib

open OMA.S_arxiv_2609_14064

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_14064.main := by
  intro R _ a b c d e
  refine ⟨!![0, a, 0; e, 0, b; 0, d, c], !![-c, d, 0; b, 0, 0; 0, 0, 0], ?_⟩
  simp [cyclic, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ, pow_succ]
  noncomm_ring