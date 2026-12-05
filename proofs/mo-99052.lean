import OMAStatements.S_mo_99052

theorem OMA.solution : type_of% @OMA.S_mo_99052.main := by
  intro X Y Z
  constructor
  · rintro ⟨x,y,z,h,hx,hy,hz⟩
    rw [← hx, ← hy, ← hz]
    have : z = -x-y := by linear_combination h
    rw [this]
    ring
  · intro h
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq X (n := 2) (by norm_num)
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq Y (n := 2) (by norm_num)
    have hp : ((Z-X-Y)/2-x*y)*((Z-X-Y)/2+x*y)=0 := by
      rw [← hx, ← hy] at h ⊢
      linear_combination h/4
    rcases mul_eq_zero.mp hp with hp | hp
    · refine ⟨x,y,-x-y, by ring, hx, hy, ?_⟩
      linear_combination -2 * hp + hx + hy
    · refine ⟨x,-y,-x+y, by ring, hx, ?_, ?_⟩
      · simpa using hy
      · linear_combination -2 * hp + hx + hy