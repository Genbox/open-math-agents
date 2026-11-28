import OMAStatements.S_oeis_a268554
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a268554.main := by
  open OMA.S_oeis_a268554 in
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [a, Nat.add_sub_cancel]
  have h4 : (4 * (m + 1)).factorial = (4*m+4) * (4*m+3) * (4*m+2) * (4*m+1) * (4*m).factorial := by
    have : 4 * (m + 1) = (4*m+3) + 1 := by ring
    rw [this, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    ring_nf
  have h3 : (3 * (m + 1)).factorial = (3*m+3) * (3*m+2) * (3*m+1) * (3*m).factorial := by
    have : 3 * (m + 1) = (3*m+2) + 1 := by ring
    rw [this, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    ring_nf
  have h2 : (2 * (m + 1)).factorial = (2*m+2) * (2*m+1) * (2*m).factorial := by
    have : 2 * (m + 1) = (2*m+1) + 1 := by ring
    rw [this, Nat.factorial_succ, Nat.factorial_succ]
    ring_nf
  rw [h4, h3, h2, Nat.factorial_succ]
  have p1 : ((m.factorial : ℚ)) ≠ 0 := by positivity
  have p2 : (((2*m).factorial : ℚ)) ≠ 0 := by positivity
  push_cast
  field_simp
  ring
