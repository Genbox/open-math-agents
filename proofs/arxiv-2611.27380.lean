import OMAStatements.S_arxiv_2611_27380

open OMA.S_arxiv_2611_27380 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_27380.main := by
  intro K _ _ _
  constructor
  · intro ε τ
    let e : Coord K ≃ₗ[K] Coord K :=
      { toFun := forward ε τ
        invFun := backward ε τ
        left_inv := by
          rintro ⟨b, c, d, f, g⟩
          cases ε <;> cases τ <;> simp [forward, backward, signed, keep, Prod.mk.injEq] <;>
            (repeat' apply And.intro) <;> first | trivial | ring
        right_inv := by
          rintro ⟨a, b, p, q, r⟩
          cases ε <;> cases τ <;> simp [forward, backward, signed, keep, Prod.mk.injEq] <;>
            (repeat' apply And.intro) <;> first | trivial | ring
        map_add' := by
          rintro ⟨b, c, d, f, g⟩ ⟨b', c', d', f', g'⟩
          cases ε <;> cases τ <;> simp [forward, signed, keep, Prod.mk.injEq] <;>
            (repeat' apply And.intro) <;> first | trivial | ring
        map_smul' := by
          rintro a ⟨b, c, d, f, g⟩
          cases ε <;> cases τ <;> simp [forward, signed, keep, Prod.mk.injEq, smul_eq_mul] <;>
            (repeat' apply And.intro) <;> first | trivial | ring }
    refine ⟨e, fun _ => rfl, fun _ => rfl, ?_⟩
    rintro ⟨b, c, d, f, g⟩
    change sector ε τ (b, c, d, f, g) ↔ common (forward ε τ (b, c, d, f, g))
    cases ε <;> cases τ <;> simp [sector, common, forward, signed, keep] <;>
      constructor
    all_goals first
      | rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆⟩
        (repeat' apply And.intro) <;> linarith
      | rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
        (repeat' apply And.intro) <;> linarith
  · intro upper
    cases upper
    · refine ⟨?_, ?_, ?_⟩
      · rintro ⟨p, q, r⟩ h
        change piece false (p, q, r) at h
        change free false (p, q - r, r)
        obtain ⟨hp, hq, hr, hpqr, hlt⟩ := h
        exact ⟨hp, sub_nonneg.mpr hlt.le, hr, sub_pos.mpr hlt⟩
      · rintro ⟨p, q, r⟩ _ ⟨p', q', r'⟩ _ h
        simp [freeCoords, Prod.mk.injEq] at h ⊢
        obtain ⟨hp, hq, hr⟩ := h
        exact ⟨hp, by linarith, hr⟩
      · rintro ⟨x, y, z⟩ h
        change free false (x, y, z) at h
        obtain ⟨hx, hy, hz, hy'⟩ := h
        have hypos : 0 < y := hy'
        refine ⟨(x, y + z, z), ?_, ?_⟩
        · change piece false (x, y + z, z)
          exact ⟨hx, by linarith, hz, by linarith, show z < y + z by linarith⟩
        · simp [freeCoords]
    · refine ⟨?_, ?_, ?_⟩
      · rintro ⟨p, q, r⟩ h
        change piece true (p, q, r) at h
        change free true (p + q - r, r - q, q)
        obtain ⟨hp, hq, hr, hpqr, hle⟩ := h
        exact ⟨sub_nonneg.mpr hpqr, sub_nonneg.mpr hle, hq, trivial⟩
      · rintro ⟨p, q, r⟩ _ ⟨p', q', r'⟩ _ h
        simp [freeCoords, Prod.mk.injEq] at h ⊢
        obtain ⟨hp, hq, hr⟩ := h
        exact ⟨by linarith, hr, by linarith⟩
      · rintro ⟨x, y, z⟩ h
        change free true (x, y, z) at h
        obtain ⟨hx, hy, hz, _⟩ := h
        refine ⟨(x + y, z, y + z), ?_, ?_⟩
        · change piece true (x + y, z, y + z)
          exact ⟨by linarith, hz, by linarith, by linarith, show z ≤ y + z by linarith⟩
        · simp [freeCoords]