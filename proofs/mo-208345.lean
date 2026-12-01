import OMAStatements.S_mo_208345

theorem OMA.solution : type_of% @OMA.S_mo_208345.main := by
  intro p q hp hp1 hq hq1 hpne hqne
  have hgen : ∀ x y : ℝ, 0<x → x<1 → 0<y → y<1 → x ≠ 1/2 →
      Real.binEntropy x < Real.binEntropy (x*(1-y)+(1-x)*y) := by
    intro x y hx hx1 hy hy1 hne
    have hdiff : x ≠ 1-x := by intro h; apply hne; linarith
    have h := Real.strictConcave_binEntropy.lt_on_open_segment'
      (show x ∈ Set.Icc (0:ℝ) 1 from ⟨le_of_lt hx, le_of_lt hx1⟩)
      (show 1-x ∈ Set.Icc (0:ℝ) 1 from ⟨by linarith, by linarith⟩)
      hdiff (show 0 < 1-y by linarith) hy (by ring : (1-y)+y=1)
    simp only [Real.binEntropy_one_sub, min_self, smul_eq_mul] at h
    have heq : (1-y)*x+y*(1-x)=x*(1-y)+(1-x)*y := by ring
    rw [heq] at h
    exact h
  constructor
  · exact hgen p q hp hp1 hq hq1 hpne
  · have h := hgen q p hq hq1 hp hp1 hqne
    have heq : q*(1-p)+(1-q)*p=p*(1-q)+(1-p)*q := by ring
    rw [heq] at h
    exact h