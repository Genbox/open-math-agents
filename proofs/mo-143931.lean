import OMAStatements.S_mo_143931

theorem OMA.solution : type_of% @OMA.S_mo_143931.main := by
  intro n predict
  let e : (Fin n → Bool) ≃ {p : (Fin n → Bool) × Bool // predict p.1 = p.2} :=
    { toFun := fun h => ⟨(h, predict h), rfl⟩
      invFun := fun p => p.1.1
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨h,b⟩, hp⟩
        simp only at hp
        subst b
        rfl }
  constructor
  · simpa using (Fintype.card_congr e).symm
  · simp [pow_succ, Nat.mul_comm]