import OMAStatements.S_mo_106881
import Mathlib
open MeasureTheory
open OMA.S_mo_106881

theorem OMA.solution : type_of% @OMA.S_mo_106881.main := by
  intro X E _ _ _ _ μ _ hμ f hf mean
  set m := μ.real Set.univ with hm
  have hint : Integrable f μ := hf.integrable (by norm_num)
  have hI : Integrable (fun x => ‖f x‖ ^ 2) μ := hf.norm.integrable_sq
  have key : ∀ c : E, energy μ (fun x => f x - c) =
      energy μ f - 2 * inner ℝ (∫ x, f x ∂μ) c + m * ‖c‖ ^ 2 := by
    intro c
    unfold energy
    have h1 : ∀ x, ‖f x - c‖ ^ 2 = ‖f x‖ ^ 2 - 2 * inner ℝ c (f x) + ‖c‖ ^ 2 := by
      intro x
      rw [norm_sub_sq_real, real_inner_comm]
    simp_rw [h1]
    have hi2 : Integrable (fun x => inner ℝ c (f x)) μ := hint.inner_const c |>.congr (by
      filter_upwards with x; simp [real_inner_comm]) 
    have hA : Integrable (fun x => ‖f x‖ ^ 2 - 2 * inner ℝ c (f x)) μ := hI.sub (hi2.const_mul 2)
    rw [integral_add hA (integrable_const _), integral_sub hI (hi2.const_mul 2),
      integral_const_mul, integral_inner hint c, integral_const, real_inner_comm]
    simp [hm, smul_eq_mul, mul_comm]
  have hmean : m • mean = ∫ x, f x ∂μ := by
    simp only [mean, smul_smul]; rw [mul_inv_cancel₀ hμ.ne', one_smul]
  have hv : ∫ x, f x ∂μ = m • mean := hmean.symm
  have c1 : ∀ c : E, energy μ (fun x => f x - c) =
      energy μ (fun x => f x - mean) + m * ‖mean - c‖ ^ 2 := by
    intro c
    rw [key c, key mean, hv, norm_sub_sq_real]
    simp only [real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [real_inner_comm]
    ring
  refine ⟨c1, ?_⟩
  intro v hv2
  have h0 := c1 0
  have hE : energy μ (fun x => f x - 0) = energy μ f := by simp
  rw [hE] at h0
  have hvnn : 0 ≤ energy μ v := integral_nonneg (fun x => by positivity)
  apply Real.sqrt_le_sqrt
  have : 0 ≤ m * ‖mean - 0‖ ^ 2 := by positivity
  linarith
