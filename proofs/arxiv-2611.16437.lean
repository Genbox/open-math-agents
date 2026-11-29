import OMAStatements.S_arxiv_2611_16437
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_16437.main := by
  intro k l m hk hl hm h
  have h7 := congrArg (fun z : ℤ => (z : ZMod 7)) h
  have h4 := congrArg (fun z : ℤ => (z : ZMod 4)) h
  push_cast at h7 h4
  have p2 : (2 : ZMod 7)^k = 2^(k%3) := by
    conv_lhs => rw [← Nat.mod_add_div k 3, pow_add, pow_mul]
    simp only [show (2 : ZMod 7)^3 = 1 by decide, one_pow, mul_one]
  have p3 : (3 : ZMod 7)^l = 3^(l%6) := by
    conv_lhs => rw [← Nat.mod_add_div l 6, pow_add, pow_mul]
    simp only [show (3 : ZMod 7)^6 = 1 by decide, one_pow, mul_one]
  have p7 : (7 : ZMod 7)^m = 0 := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp [pow_succ, show (7 : ZMod 7) = 0 by decide]
  rw [p2, p3, p7] at h7
  have kl : k % 3 < 3 := Nat.mod_lt _ (by omega)
  have ll : l % 6 < 6 := Nat.mod_lt _ (by omega)
  have lo : l % 2 = 1 := by
    interval_cases hk3 : k % 3 <;> interval_cases hl6 : l % 6
    all_goals first | omega | (exfalso; revert h7; decide)
  have p34 : (3 : ZMod 4)^l = 3^(l%2) := by
    conv_lhs => rw [← Nat.mod_add_div l 2, pow_add, pow_mul]
    simp only [show (3 : ZMod 4)^2 = 1 by decide, one_pow, mul_one]
  have p74 : (7 : ZMod 4)^m = 3^(m%2) := by
    conv_lhs => rw [← Nat.mod_add_div m 2, pow_add, pow_mul]
    simp only [show (7 : ZMod 4) = 3 by decide, show (3 : ZMod 4)^2 = 1 by decide, one_pow, mul_one]
  rw [p34, lo, p74] at h4
  have mm : m % 2 < 2 := Nat.mod_lt _ (by omega)
  have p24 : (2 : ZMod 4)^k * 2 = 0 := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [pow_succ]
    calc
      (2 : ZMod 4)^n * 2 * 2 = 2^n * (2*2) := by ring
      _ = 0 := by rw [show (2 : ZMod 4) * 2 = 0 by decide]; simp
  constructor
  · exact lo
  · interval_cases hm2 : m % 2
    · have bad : (2 : ZMod 4) = 0 := by linear_combination -h4 + p24
      exact False.elim ((by decide : (2 : ZMod 4) ≠ 0) bad)
    · rfl