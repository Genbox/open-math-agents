import OMAStatements.S_mo_372134
import Mathlib

open OMA.S_mo_372134


theorem OMA.solution : type_of% @OMA.S_mo_372134.main := by
  intro n hn hp
  have hs : (ArithmeticFunction.sigma 1 n : ℚ) = 2 * n := by exact_mod_cast hp
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hn2 : (n : ℚ) + 2 ≠ 0 := by positivity
  have h2 : (2 * (n : ℚ)) / n = 2 := by field_simp
  have hΔ : (E n).Δ = 16 * (n : ℚ) ^ 2 * 4 * ((n : ℚ) + 2) ^ 2 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, E, hs, h2]
    field_simp
    ring
  have hc : (E n).c₄ = 16 * ((n : ℚ) ^ 2 + 2 * n + 4) := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, E, hs, h2]
    field_simp
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hΔ]; positivity
  · rw [hΔ, hc]; field_simp; ring
  · rw [WeierstrassCurve.Affine.equation_iff]
    simp only [E, hs, h2]; field_simp; ring
  · rw [WeierstrassCurve.Affine.equation_iff]
    simp only [E, hs, h2]; field_simp; ring

