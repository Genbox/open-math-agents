import OMAStatements.S_mse_3589121

private theorem from_commuting_pairs (n k : ℕ) [NeZero n]
    (h : ((Finset.univ : Finset (DihedralGroup n × DihedralGroup n)).filter
      (fun p => p.1*p.2 = p.2*p.1)).card = k*(2*n)) :
    Nat.card (ConjClasses (DihedralGroup n)) = k := by
  have hc : Nat.card {p : DihedralGroup n × DihedralGroup n // Commute p.1 p.2} = k*(2*n) := by
    change Nat.card {p : DihedralGroup n × DihedralGroup n // p.1*p.2 = p.2*p.1} = _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact h
  rw [card_comm_eq_card_conjClasses_mul_card, DihedralGroup.nat_card] at hc
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos Nat.zero_lt_two (NeZero.pos n)) hc

theorem OMA.solution : type_of% @OMA.S_mse_3589121.main := by
  exact ⟨from_commuting_pairs 4 5 (by decide +kernel),
    from_commuting_pairs 8 7 (by decide +kernel),
    from_commuting_pairs 16 11 (by decide +kernel),
    from_commuting_pairs 32 19 (by decide +kernel),
    from_commuting_pairs 64 35 (by decide +kernel)⟩