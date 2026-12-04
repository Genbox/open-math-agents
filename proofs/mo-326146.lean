import OMAStatements.S_mo_326146

open OMA.S_mo_326146

theorem OMA.solution : type_of% @OMA.S_mo_326146.main := by
  intro n p hn
  let E : (Fin 10 → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun c i => ∑ j, c j * monomials (p i) j
      map_add' := by
        intro x y
        ext i
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        ext i
        simp [Finset.mul_sum, mul_assoc] }
  have hnot : ¬ Function.Injective E := by
    intro hi
    have h := LinearMap.finrank_le_finrank_of_injective hi
    simp at h
    omega
  have hnot' : ∃ x y, E x = E y ∧ x ≠ y := by
    simpa [Function.Injective] using hnot
  obtain ⟨x, y, hxy, hne⟩ := hnot'
  refine ⟨x - y, sub_ne_zero.mpr hne, ?_⟩
  intro i
  have hz : E (x - y) = 0 := by simp [hxy]
  exact congrFun hz i