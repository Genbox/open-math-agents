import OMAStatements.S_mo_101651
import Mathlib

open Matrix
open OMA.S_mo_101651

theorem OMA.solution : type_of% @OMA.S_mo_101651.main := by
  intro n M b i A c hA
  have hsq : 0 < A.det ^ 2 := by positivity
  constructor
  · rintro ⟨x, hx, hnn⟩ j
    have h1 : Matrix.cramer A c = A.det • x := by
      rw [Matrix.cramer_eq_adjugate_mulVec, ← hx, Matrix.mulVec_mulVec, Matrix.adjugate_mul]
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2 := congrFun h1 j
    rw [Matrix.cramer_apply] at h2
    rw [h2]
    simp only [Pi.smul_apply, smul_eq_mul]
    have := hnn j
    nlinarith [mul_nonneg hsq.le this]
  · intro h
    refine ⟨A.det⁻¹ • Matrix.cramer A c, ?_, ?_⟩
    · rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hA, one_smul]
    · intro j
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply]
      have := h j
      have e : A.det⁻¹ * (A.updateCol j c).det = (A.det * (A.updateCol j c).det) / A.det ^ 2 := by
        field_simp
      rw [e]
      positivity
