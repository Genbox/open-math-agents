import OMAStatements.S_arxiv_2611_32003
import Mathlib

open OMA.S_arxiv_2611_32003

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_32003.main := by
  intro R _ m q hm0 hm
  have hbound (i : ℕ) : i + 1 ≤ m i := by
    induction i with
    | zero => exact hm0
    | succ i ih => have hi : m i < m (i + 1) := hm (Nat.lt_succ_self i); omega
  intro N
  have step (i : ℕ) (hi : N ≤ i) (k : ℕ) (hk : k ≤ N) :
      PowerSeries.coeff k (composition m q (i + 1)) =
        PowerSeries.coeff k (composition m q i) := by
    have hlt : k < m i := by have := hbound i; omega
    have hzero :
        PowerSeries.coeff k (PowerSeries.monomial (m i) (q i) * composition m q i) = 0 := by
      rw [PowerSeries.coeff_mul]
      apply Finset.sum_eq_zero
      intro ab hab
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      have hne : ab.1 ≠ m i := by omega
      simp [PowerSeries.coeff_monomial, hne]
    simp [composition, add_mul, hzero]
  have stable (i : ℕ) (hi : N ≤ i) (k : ℕ) (hk : k ≤ N) :
      PowerSeries.coeff k (composition m q i) = PowerSeries.coeff k (composition m q N) := by
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ i hi ih => exact (step i hi k hk).trans ih
  exact ⟨N, fun i j hi hj k hk => (stable i hi k hk).trans (stable j hj k hk).symm⟩