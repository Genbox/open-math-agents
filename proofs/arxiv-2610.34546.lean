import OMAStatements.S_arxiv_2610_34546
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_34546.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simpa using Real.Gamma_nat_eq_factorial k