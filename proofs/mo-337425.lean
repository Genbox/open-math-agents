import OMAStatements.S_mo_337425
import Mathlib

open OMA.S_mo_337425

theorem OMA.solution : type_of% @OMA.S_mo_337425.main := by
  constructor
  · simp only [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add]
    rw [intervalIntegral.integral_const_mul, integral_sin_sq]
    simp only [Real.sin_neg, Real.sin_pi, Real.cos_neg, Real.cos_pi, zero_mul,
      neg_zero, sub_zero, zero_sub, sub_neg_eq_add]
    ring
  · nlinarith [Real.pi_gt_three]