import OMAStatements.S_arxiv_2610_19010
import Mathlib
open OMA.S_arxiv_2610_19010

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_19010.main := by
  have hprod : ∀ k : ℕ, (∏ i ∈ Finset.range k, ((i : ℝ)+1)) = (k.factorial : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => simp [Finset.prod_range_succ, Nat.factorial_succ, ih, mul_comm]
  intro k
  constructor
  · simp only [r, zero_add, hprod]
    exact div_self (by positivity)
  · intro x
    have hp1 : (∏ i ∈ Finset.range (k+1), (x + (i : ℝ) + 1)) =
        (∏ i ∈ Finset.range k, (x + (i : ℝ) + 1)) * (x + (k : ℝ) + 1) := by
      rw [Finset.prod_range_succ]
    have hp2 : (∏ i ∈ Finset.range (k+1), ((x-1) + (i : ℝ) + 1)) =
        x * (∏ i ∈ Finset.range k, (x + (i : ℝ) + 1)) := by
      rw [Finset.prod_range_succ', mul_comm]
      simp only [Nat.cast_zero, add_zero, sub_add_cancel]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      push_cast
      ring
    simp only [r, hp1, hp2, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hk : (k.factorial : ℝ) ≠ 0 := by positivity
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring