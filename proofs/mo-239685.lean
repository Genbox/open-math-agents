import OMAStatements.S_mo_239685

theorem OMA.solution : type_of% @OMA.S_mo_239685.main := by
  intro R inst h β hc hreg hβ x y z
  have hi : ∀ a b c, h*(h*β (β a b) c) = (a*b-b*a)*c-c*(a*b-b*a) := by
    intro a b c
    rw [hβ]
    calc
      h * (β a b * c - c * β a b) = (h*β a b)*c-c*(h*β a b) := by
        rw [mul_sub, ← mul_assoc, ← mul_assoc, hc c, mul_assoc]
        noncomm_ring
      _ = (a*b-b*a)*c-c*(a*b-b*a) := by rw [hβ]
  apply hreg
  apply hreg
  rw [mul_add, mul_add, mul_add, mul_add, hi, hi, hi]
  noncomm_ring