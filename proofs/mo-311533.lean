import OMAStatements.S_mo_311533
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_311533.main := by
  intro n hn
  constructor
  · apply Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    simp [Nat.prime_two, Finset.mem_range]
    omega
  · calc
      (∑ p ∈ (Finset.range (n+1)).filter Nat.Prime, n.choose p) ≤
          ∑ p ∈ Finset.range (n+1), n.choose p := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intros
            exact Nat.zero_le _
      _ = 2^n := Nat.sum_range_choose n