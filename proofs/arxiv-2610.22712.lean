import OMAStatements.S_arxiv_2610_22712
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_22712.main := by
  intro a b c y y₁ y₂ h₁ h₂
  have hn₁ : y - y₁ ≠ 0 := sub_ne_zero.mpr h₁
  have hn₂ : y - y₂ ≠ 0 := sub_ne_zero.mpr h₂
  field_simp
  ring