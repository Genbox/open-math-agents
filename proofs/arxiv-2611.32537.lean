import OMAStatements.S_arxiv_2611_32537
import Mathlib

open scoped BigOperators
open MeasureTheory Set
open OMA.S_arxiv_2611_32537

private theorem hasDerivAt_li {x : ℝ} (hx : 2 ≤ x) :
    HasDerivAt logarithmicIntegral (Real.log x)⁻¹ x := by
  have hcont (t : ℝ) (ht : 1 < t) : ContinuousAt (fun u : ℝ => (Real.log u)⁻¹) t := by
    have hlog : Real.log t ≠ 0 := (Real.log_pos ht).ne'
    have ht0 : t ≠ 0 := by linarith
    fun_prop
  apply intervalIntegral.integral_hasDerivAt_right
  · apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [uIcc_of_le hx] at ht
    exact (hcont t (by linarith [ht.1])).continuousWithinAt
  · have hm : Measurable (fun u : ℝ => (Real.log u)⁻¹) := by fun_prop
    exact hm.aestronglyMeasurable.stronglyMeasurableAtFilter
  · exact hcont x (by linarith)

private theorem modelMass_eq {x : ℝ} (hx : 2 ≤ x) :
    modelMass x = logarithmicIntegral x * Real.log x - x + 2 := by
  have hderiv (t : ℝ) (ht : 2 ≤ t) :
      HasDerivAt (fun u => logarithmicIntegral u * Real.log u - u)
        (logarithmicIntegral t / t) t := by
    have ht0 : t ≠ 0 := by linarith
    have hlog : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
    have h := ((hasDerivAt_li ht).mul (Real.hasDerivAt_log ht0)).sub (hasDerivAt_id t)
    change HasDerivAt (fun u => logarithmicIntegral u * Real.log u - u)
      ((Real.log t)⁻¹ * Real.log t + logarithmicIntegral t * t⁻¹ - 1) t at h
    rw [inv_mul_cancel₀ hlog, add_comm (1 : ℝ), add_sub_cancel_right, ← div_eq_mul_inv] at h
    exact h
  have hint : IntervalIntegrable (fun t => logarithmicIntegral t / t) volume 2 x := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [uIcc_of_le hx] at ht
    exact ((hasDerivAt_li ht.1).continuousAt.div continuousAt_id (by change t ≠ 0; linarith [ht.1])).continuousWithinAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht =>
    hderiv t ((uIcc_of_le hx ▸ ht).1)) hint
  change modelMass x = _ at h
  simpa [logarithmicIntegral, sub_neg_eq_add] using h

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_32537.main := by
  intro x hx
  have hθ := Chebyshev.theta_eq_primeCounting_mul_log_sub_integral hx
  have hmass : primeMass x = (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x - Chebyshev.theta x := by
    change Chebyshev.theta x = _ - primeMass x at hθ
    linarith
  refine ⟨?_, hmass, modelMass_eq hx⟩
  rw [hmass, Chebyshev.theta_eq_sum_primesLE, ← Nat.primesLE_card_eq_primeCounting,
    ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have hp2 := (Nat.mem_primesLE.mp hp).2.two_le
  rw [Real.log_div (by linarith : x ≠ 0) (by exact_mod_cast (show p ≠ 0 by omega))]