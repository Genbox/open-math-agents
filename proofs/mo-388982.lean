import OMAStatements.S_mo_388982

theorem OMA.solution : type_of% @OMA.S_mo_388982.main := by
  have h8 : ∀ x m : ZMod 8, x ^ 2 ≠ m ^ 2 + 2 := by decide +kernel
  intro M m x hM h
  have hmod : x ^ 2 ≡ m ^ 2 + 2 [MOD 8] := Nat.ModEq.of_dvd hM h
  have hz : (x : ZMod 8) ^ 2 = (m : ZMod 8) ^ 2 + 2 := by
    exact_mod_cast (ZMod.natCast_eq_natCast_iff (x ^ 2) (m ^ 2 + 2) 8).2 hmod
  exact h8 x m hz