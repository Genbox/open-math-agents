import OMAStatements.S_mo_214942

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_214942.main := by
  intro t ht m
  have ha : 0 < (1 : ℝ) / (4 * t) := by positivity
  have h := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact ha (m : ℝ)
  have he : ∀ x : ℝ, -(1 / (4 * t)) * x ^ 2 = -x ^ 2 / (4 * t) := by
    intro x
    ring
  simp only [Real.rpow_natCast, he] at h
  simpa only [zero_div, div_eq_mul_inv, mul_assoc, zero_mul] using
    h.div_const (Real.sqrt (4 * Real.pi * t))