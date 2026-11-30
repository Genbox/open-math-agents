import OMAStatements.S_mo_181934
import Mathlib

open OMA.S_mo_181934
open scoped ContDiff

private lemma deriv_pw (j : ℕ) (x : ℝ) :
    deriv (fun x : ℝ => x ^ (j + 1) / ((j : ℝ) + 1)) x = x ^ j := by
  have hk0 : ((j : ℝ) + 1) ≠ 0 := by positivity
  rw [deriv_div_const, (hasDerivAt_pow (j + 1) x).deriv]
  push_cast
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_181934.main := by
  rintro ⟨N, hN1, hN2⟩
  obtain ⟨δ, hδ, hδ2⟩ := hN2 (1/2) (by norm_num)
  set j : ℕ := ⌈2 / δ⌉₊ + 1 with hj
  have hjgt : 2 / δ < (j : ℝ) := by
    have := Nat.le_ceil (2 / δ)
    rw [hj]; push_cast; linarith
  have hj1 : (1 : ℝ) ≤ j := by
    rw [hj]; push_cast; have := Nat.cast_nonneg (α := ℝ) ⌈2 / δ⌉₊; linarith
  set u : ℝ → ℝ := fun x => x ^ (j + 1) / ((j : ℝ) + 1) with hu
  have hcd : ContDiff ℝ ∞ u := by
    rw [hu]; fun_prop
  have hE : energy u < δ := by
    unfold energy
    have e1 : ∀ x, u x ^ 2 + deriv u x ^ 2 = (1 / ((j : ℝ) + 1) ^ 2) * x ^ (2 * j + 2) + x ^ (2 * j) := by
      intro x
      rw [hu, deriv_pw]
      field_simp
      ring
    simp_rw [e1]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_pow, integral_pow]
    · simp
      have hj0 : (0 : ℝ) < j := by linarith
      have h2 : δ * j > 2 := by
        have := (div_lt_iff₀ hδ).mp hjgt
        linarith
      have a1 : (((j:ℝ) + 1) ^ 2)⁻¹ * ((2 * (j:ℝ) + 2 + 1))⁻¹ ≤ 1 / (2 * j + 1) := by
        rw [← one_div, ← one_div, one_div_mul_one_div]
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      have a2 : ((2 * (j:ℝ) + 1))⁻¹ = 1 / (2 * j + 1) := by simp
      rw [a2]
      have a3 : 2 / (2 * (j:ℝ) + 1) < δ := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      linarith [show (2:ℝ) / (2 * j + 1) = 1 / (2 * j + 1) + 1 / (2 * j + 1) by ring]
    · exact (by fun_prop : Continuous fun x : ℝ => (1 / ((j : ℝ) + 1) ^ 2) * x ^ (2 * j + 2)).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun x : ℝ => x ^ (2 * j)).intervalIntegrable _ _
  have h1 := hδ2 u hcd hE
  rw [hN1 u hcd, hu] at h1
  have : deriv (fun x : ℝ => x ^ (j + 1) / ((j : ℝ) + 1)) 1 = 1 := by
    rw [deriv_pw]; simp
  rw [this] at h1
  norm_num at h1
