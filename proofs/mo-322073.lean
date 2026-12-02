import OMAStatements.S_mo_322073

theorem OMA.solution : type_of% @OMA.S_mo_322073.main := by
  intro C q hC h0 hs
  have hb : ∀ n, 2 ^ (C^n) ≤ q n := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      calc
        2 ^ (C^(n+1)) = (2 ^ (C^n)) ^ C := by rw [pow_succ, pow_mul]
        _ ≤ (q n)^C := Nat.pow_le_pow_left ih C
        _ ≤ q (n+1) := hs n
  exact ⟨hb, fun n N hn => le_trans (hb n) hn⟩