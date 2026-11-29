import OMAStatements.S_arxiv_2611_27472

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_27472.main := by
  intro G _ a b c hab hbc hac q
  have hcb : c⁻¹*b*c=b*c*b⁻¹ := by
    calc
      c⁻¹*b*c = c⁻¹*(b*c*b)*b⁻¹ := by group
      _ = c⁻¹*(c*b*c)*b⁻¹ := by rw [hbc]
      _ = b*c*b⁻¹ := by group
  have hpow : c⁻¹*b^q*c=b*c^q*b⁻¹ := by
    calc
      c⁻¹*b^q*c = (c⁻¹*b*c)^q := by simpa using (conj_zpow (a := c⁻¹) (b := b) (i := q)).symm
      _ = (b*c*b⁻¹)^q := by rw [hcb]
      _ = b*c^q*b⁻¹ := conj_zpow
  have habconj : a*b*a⁻¹ = b⁻¹*a*b := by
    calc
      a*b*a⁻¹ = b⁻¹*(b*a*b)*a⁻¹ := by group
      _ = b⁻¹*(a*b*a)*a⁻¹ := by rw [hab]
      _ = b⁻¹*a*b := by group
  have habinv : a*b⁻¹*a⁻¹ = b⁻¹*a⁻¹*b := by
    have h := congrArg Inv.inv habconj
    simpa [mul_inv_rev, mul_assoc] using h
  have hacq : a*c^q=c^q*a := (show Commute a c from hac).zpow_right q |>.eq
  calc
    b*(a*c⁻¹*b^q*c*a⁻¹) = b*a*(c⁻¹*b^q*c)*a⁻¹ := by group
    _ = b*a*(b*c^q*b⁻¹)*a⁻¹ := by rw [hpow]
    _ = (b*a*b)*c^q*(b⁻¹*a⁻¹) := by group
    _ = (a*b*a)*c^q*(b⁻¹*a⁻¹) := by rw [hab]
    _ = a*b*(a*c^q)*(b⁻¹*a⁻¹) := by group
    _ = a*b*(c^q*a)*(b⁻¹*a⁻¹) := by rw [hacq]
    _ = a*b*c^q*(a*b⁻¹*a⁻¹) := by group
    _ = a*b*c^q*(b⁻¹*a⁻¹*b) := by rw [habinv]
    _ = a*(b*c^q*b⁻¹)*a⁻¹*b := by group
    _ = a*(c⁻¹*b^q*c)*a⁻¹*b := by rw [←hpow]
    _ = (a*c⁻¹*b^q*c*a⁻¹)*b := by group