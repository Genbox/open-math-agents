import OMAStatements.S_arxiv_2610_32930
import Mathlib
open OMA.S_arxiv_2610_32930

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_32930.main := by
  intro n m hn hm
  rcases hm with ⟨h4, he, hmem, hmin⟩
  have hprev : n-1+1 = n := by omega
  have hlo : 2^n+2 < m := by
    by_contra h
    have hm1 : m ≤ 2^((n-1)+1)+2 := by rw [hprev]; omega
    have hj : n-1 ∈ {j : ℕ | 2 ≤ j ∧ m ≤ 2^(j+1)+2} := ⟨by omega, hm1⟩
    have ht := hmin hj
    omega
  have hp : 2^n % 2 = 0 := by
    cases n with
    | zero => omega
    | succ n => simp [pow_succ, Nat.mul_mod]
  have hm_even : m % 2 = 0 := Nat.even_iff.mp he
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · omega
  · have ht := hmem.2
    omega