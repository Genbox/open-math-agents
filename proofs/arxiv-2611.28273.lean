import OMAStatements.S_arxiv_2611_28273
import Mathlib
open OMA.S_arxiv_2611_28273

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_28273.main := by
  intro G H _ _ f x y z
  dsimp [cauchy]
  simp only [← add_assoc]
  constructor <;> abel