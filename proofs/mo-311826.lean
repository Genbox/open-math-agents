import OMAStatements.S_mo_311826

theorem OMA.solution : type_of% @OMA.S_mo_311826.main := by
  intro G _ _ f hf
  have hone : f 1 = 0 := by
    have h := hf 1 1
    simp only [one_mul] at h
    omega
  let φ : G →* Multiplicative ℤ :=
    { toFun := fun g => Multiplicative.ofAdd (f g)
      map_one' := by simpa using hone
      map_mul' := by intro g h; exact hf g h }
  intro g
  obtain ⟨n, hn, hpow⟩ := (isOfFinOrder_of_finite g).exists_pow_eq_one
  have hfin : IsOfFinOrder (φ g) := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by
    rw [← map_pow, hpow, map_one]⟩
  have hz : φ g = 1 := hfin.eq_one'
  exact congrArg Multiplicative.toAdd hz