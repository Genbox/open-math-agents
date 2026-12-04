import OMAStatements.S_mo_234651

open OMA.S_mo_234651

theorem OMA.solution : type_of% @OMA.S_mo_234651.main := by
  intro a b c d e p q r s x y k hk hdet
  have hd : (k*p)*(k*s)-(k*q)*(k*r) ≠ 0 := by
    have he : (k*p)*(k*s)-(k*q)*(k*r) = k^2 * (p*s-q*r) := by ring
    rw [he]
    exact mul_ne_zero (pow_ne_zero _ hk) hdet
  unfold quartic
  field_simp
  <;> ring