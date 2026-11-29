import OMAStatements.S_arxiv_2611_03380
import Mathlib
open OMA.S_arxiv_2611_03380

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_03380.main := by
  intro Y Z g
  constructor
  · rintro ⟨x,y⟩
    cases x <;> cases y <;> rfl
  · rintro ⟨x,y,z⟩
    cases x <;> cases y <;> cases z <;> rfl