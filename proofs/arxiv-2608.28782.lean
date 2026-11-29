import OMAStatements.S_arxiv_2608_28782
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_28782.main := by
  intro F h n
  have aux : ∀ n : ℕ,
      F (n+1) = (Nat.fib n : ℝ)*F 0 + (Nat.fib (n+1) : ℝ)*F 1 ∧
      F (n+2) = (Nat.fib (n+1) : ℝ)*F 0 + (Nat.fib (n+2) : ℝ)*F 1 := by
    intro n
    induction n with
    | zero =>
      simp [Nat.fib, h 0, add_comm]
    | succ n ih =>
      constructor
      · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih.2
      · rw [show n+1+2 = (n+1)+2 by rfl, h (n+1)]
        rw [show n+1+1 = n+2 by omega, ih.2, ih.1]
        simp only [Nat.fib_add_two, Nat.cast_add]
        ring
  exact (aux n).1