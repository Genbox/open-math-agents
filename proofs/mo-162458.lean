import OMAStatements.S_mo_162458

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_162458.main := by
  rintro ⟨A, B, C, hd, rfl, hc, hz⟩
  have ha : A = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    exact Set.disjoint_left.mp hd hx hx
  subst A
  simp only [Set.empty_union] at hc
  have h := measure_mono_null hc hz
  have hv : volume (Set.Icc (0 : ℝ) 1) = 1 := by norm_num
  rw [hv] at h
  norm_num at h