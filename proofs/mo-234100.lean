import OMAStatements.S_mo_234100

theorem OMA.solution : type_of% @OMA.S_mo_234100.main := by
  intro p hp
  constructor
  · intro B hB ⟨a, ha, haB, hz⟩
    have hd : p ∣ a := (ZMod.natCast_eq_zero_iff a p).1 hz
    have hpa : p ≤ a := Nat.le_of_dvd (by omega) hd
    omega
  constructor
  · exact (ZMod.natCast_eq_zero_iff p p).2 (dvd_refl p)
  · intro hz
    have hd : p ∣ 1 := (ZMod.natCast_eq_zero_iff 1 p).1 (by simpa using hz)
    have h := Nat.le_of_dvd (by decide : 0 < 1) hd
    omega