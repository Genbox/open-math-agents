import OMAStatements.S_mo_327159
import Mathlib

open OMA.S_mo_327159

theorem OMA.solution : type_of% @OMA.S_mo_327159.main := by
  intro x₁ x₂ y₁ y₂ z₁ z₂
  simp only [Complex.ext_iff, Complex.mul_re, Complex.mul_im,
    pow_two]
  constructor <;> intro h <;> constructor <;> nlinarith [h.1, h.2]