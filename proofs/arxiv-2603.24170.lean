import OMAStatements.S_arxiv_2603_24170

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_24170.main := by
  intro n p hp
  have h := Nat.add_choose_eq p (n - p) p
  rw [Nat.add_sub_of_le hp, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  exact h.symm