import OMAStatements.S_arxiv_2611_32519
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_32519.main := by
  intro n
  induction n with
  | zero => norm_num [Nat.fib]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : Nat.fib (3*n+3) = Nat.fib (3*n+1) + Nat.fib (3*n+2) := by simpa [Nat.add_assoc] using (@Nat.fib_add_two (3*n+1))
    have h2 : Nat.fib (3*n+4) = Nat.fib (3*n+2) + Nat.fib (3*n+3) := by simpa [Nat.add_assoc] using (@Nat.fib_add_two (3*n+2))
    have h3 : Nat.fib (3*n+5) = Nat.fib (3*n+3) + Nat.fib (3*n+4) := by simpa [Nat.add_assoc] using (@Nat.fib_add_two (3*n+3))
    have hk : 2 * ((∑ i ∈ Finset.range n, Nat.fib (3*(i+1))) + Nat.fib (3*n+3)) + 1 = Nat.fib (3*n+5) := by omega
    simpa [Nat.succ_eq_add_one, Nat.mul_add, Nat.add_assoc] using hk