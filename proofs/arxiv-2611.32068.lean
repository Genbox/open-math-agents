import OMAStatements.S_arxiv_2611_32068
import Mathlib

open OMA.S_arxiv_2611_32068

private lemma geom_lt_twice (p : ℕ) (hp : 2 ≤ p) (a : ℕ) :
    (∑ e ∈ Finset.range (a + 1), p ^ e) < 2 * p ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ]
    have hle : 2 * p ^ a ≤ p ^ (a + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ hp
    have hlt := ih.trans_le hle
    omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_32068.main := by
  intro threshold p a _ hp
  have hsubset : restrictedDivisors threshold (p ^ a) ⊆ (p ^ a).divisors := by
    classical
    unfold restrictedDivisors
    exact Finset.filter_subset _ _
  calc
    restrictedSum threshold (p ^ a) ≤ ∑ d ∈ (p ^ a).divisors, d :=
      Finset.sum_le_sum_of_subset hsubset
    _ = ∑ e ∈ Finset.range (a + 1), p ^ e := by
      rw [Nat.divisors_prime_pow hp, Finset.sum_map]
      rfl
    _ < 2 * p ^ a := geom_lt_twice p hp.two_le a