import OMAStatements.S_mo_284420

theorem OMA.solution : type_of% @OMA.S_mo_284420.main := by
  intro a b c x₁ x₂ ha hc hdet
  have hc0 : c ≠ 0 := ne_of_gt hc
  constructor
  · intro y
    have hsq : 0 ≤ c*(y+b*x₁/c)^2 := mul_nonneg hc.le (sq_nonneg _)
    have hid : (a*x₁^2+2*b*x₁*y+c*y^2) -
        (a*x₁^2+2*b*x₁*(-b*x₁/c)+c*(-b*x₁/c)^2) = c*(y+b*x₁/c)^2 := by
      field_simp
      <;> ring
    linarith
  · have hid : -b*x₂/c - (-b*x₁/c) = -(b/c)*(x₂-x₁) := by ring
    rw [hid, abs_mul, abs_neg]