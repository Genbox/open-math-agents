import OMAStatements.S_mse_1971626

theorem OMA.solution : type_of% @OMA.S_mse_1971626.main := by
  intro n hn hu
  rcases Nat.even_or_odd n with hev | hod
  · obtain ⟨k,hk⟩ := hev
    have e : n=2*k := by omega
    rcases Nat.even_or_odd k with hk' | hk'
    · obtain ⟨r,hr⟩ := hk'
      exact ⟨r,by omega⟩
    · have h : k.totient = n.totient := by rw [e,Nat.totient_two_mul_of_odd hk']
      have he := hu k h
      omega
  · have he := hu (2*n) (Nat.totient_two_mul_of_odd hod)
    omega