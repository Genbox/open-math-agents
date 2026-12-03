import OMAStatements.S_mo_348209

theorem OMA.solution : type_of% @OMA.S_mo_348209.main := by
  intro d hd N hN
  have hsum : ∀ N, 2 ≤ N → (∑ i ∈ Finset.range N, (-1 : ℤ)^i * (d i : ℤ)) = (d 0 : ℤ) - d 1 := by
    intro N hN
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
    induction k with
    | zero => norm_num [Finset.sum_range_succ] <;> ring
    | succ k ih =>
      rw [show 2 + (k+1) = (2+k)+1 by omega, Finset.sum_range_succ, hd (2+k) (by omega)]
      simp [ih]
  rw [hsum N hN]
  constructor
  · intro h
    have h1 : (d 1 : ℤ) = 0 := by omega
    exact_mod_cast h1
  · intro h
    simp [h]