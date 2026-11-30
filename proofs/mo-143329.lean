import OMAStatements.S_mo_143329

open OMA.S_mo_143329

theorem OMA.solution : type_of% @OMA.S_mo_143329.main := by
  intro S T s t R hs ht
  have hst : 0 < s*t := mul_pos hs ht
  have habs (x y : ℝ) : 2 * |x*y/(s*t)| ≤ (x/s)^2 + (y/t)^2 := by
    have h : |(x/s)*(y/t)| ≤ ((x/s)^2+(y/t)^2)/2 := by
      apply abs_le.mpr
      constructor <;> nlinarith [sq_nonneg (x/s-y/t), sq_nonneg (x/s+y/t)]
    have he : (x/s)*(y/t) = x*y/(s*t) := by field_simp
    rw [he] at h
    linarith
  have hterm (x y : ℝ) (hR : R ≤ |x*y|) :
      Real.exp (-(x/s)^2-(y/t)^2) ≤
        Real.exp (-R/(s*t)) * Real.exp (-(x/s)^2/2) * Real.exp (-(y/t)^2/2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hR' : R/(s*t) ≤ |x*y/(s*t)| := by
      rw [abs_div, abs_of_pos hst]
      exact div_le_div_of_nonneg_right hR hst.le
    have hn : -R/(s*t) = -(R/(s*t)) := by ring
    rw [hn]
    nlinarith [habs x y]
  calc
    (∑ x ∈ S, ∑ y ∈ T, if R ≤ |x*y| then Real.exp (-(x/s)^2-(y/t)^2) else 0) ≤
        ∑ x ∈ S, ∑ y ∈ T, Real.exp (-R/(s*t)) * Real.exp (-(x/s)^2/2) * Real.exp (-(y/t)^2/2) := by
      apply Finset.sum_le_sum
      intro x hx
      apply Finset.sum_le_sum
      intro y hy
      split_ifs with h
      · exact hterm x y h
      · positivity
    _ = Real.exp (-R/(s*t)) * (∑ x ∈ S, Real.exp (-(x/s)^2/2)) *
        (∑ y ∈ T, Real.exp (-(y/t)^2/2)) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]