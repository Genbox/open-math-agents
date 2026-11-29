import OMAStatements.S_arxiv_2609_38544
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_38544.main := by
  intro r a b hr ha hab htri hprod
  dsimp
  constructor
  · omega
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · omega
  constructor <;> omega