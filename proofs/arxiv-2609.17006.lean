import OMAStatements.S_arxiv_2609_17006
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_17006.main := by
  intro R M _ _ _ u v f g
  constructor <;> ext x <;> simp [LinearMap.smulRight_apply, smul_smul, mul_comm]