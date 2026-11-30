import OMAStatements.S_mo_121390

theorem OMA.solution : type_of% @OMA.S_mo_121390.main := by
  intro m n C b
  constructor
  · rintro ⟨x,hx⟩ i hi
    obtain ⟨j,hc,hxj⟩ := (hx i).2 hi
    refine ⟨j,hc,?_⟩
    intro k hk
    cases hck : C k j with
    | false => rfl
    | true =>
      have hb := (hx k).1 ⟨j,hck,hxj⟩
      simp [hk] at hb
  · intro h
    let x : Fin n → Bool := fun j => decide (∀ k, b k = false → C k j = false)
    refine ⟨x,?_⟩
    intro i
    constructor
    · rintro ⟨j,hc,hx⟩
      by_contra hb
      have hbf : b i = false := by cases hbi : b i <;> simp_all
      have hj : ∀ k, b k = false → C k j = false := of_decide_eq_true hx
      have := hj i hbf
      simp_all
    · intro hi
      obtain ⟨j,hc,hj⟩ := h i hi
      exact ⟨j,hc,decide_eq_true hj⟩