import OMAStatements.S_arxiv_2608_29968
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_29968.main := by
  intro R _ a k
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> noncomm_ring