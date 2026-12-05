import OMAStatements.S_mo_352320
import Mathlib

open Polynomial OMA.S_mo_352320

theorem OMA.solution : type_of% @OMA.S_mo_352320.main := by
  constructor
  · simp [fiber]
  · intro s hs
    apply top_unique
    intro p hp
    have h₁ : X ∈ fiber s := Ideal.subset_span (by simp)
    have h₂ : X + C s ∈ fiber s := Ideal.subset_span (by simp)
    have h₃ : C s ∈ fiber s := by
      simpa using (fiber s).sub_mem h₂ h₁
    have h₄ := (fiber s).mul_mem_left (C s⁻¹) h₃
    have hone : (1 : ℚ[X]) ∈ fiber s := by
      simpa [← Polynomial.C_mul, inv_mul_cancel₀ hs] using h₄
    simpa using (fiber s).mul_mem_left p hone