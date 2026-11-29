import OMAStatements.S_arxiv_2610_16619
import Mathlib
open OMA.S_arxiv_2610_16619

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_16619.main := by
  intro q n i j hq hn hi hj
  have hadd (a b : ℕ) : exponent q n (a+b) = exponent q n a +
      (q : ZMod (modulus q n))^a * exponent q n b := by
    simp only [exponent, Finset.sum_range_add, pow_add, Finset.mul_sum]
  have hz : exponent q n n = 0 := by
    simp only [exponent, ← Nat.cast_pow, ← Nat.cast_sum]
    exact ZMod.natCast_self (modulus q n)
  have hperiod (a : ℕ) : exponent q n (a+n) = exponent q n a := by
    rw [hadd, hz, mul_zero, add_zero]
  have hmultiple (a b : ℕ) : exponent q n (a+n*b) = exponent q n a := by
    induction b with
    | zero => simp
    | succ b ih => rw [Nat.mul_succ, ← Nat.add_assoc, hperiod, ih]
  calc
    exponent q n i + (q : ZMod (modulus q n))^i * exponent q n j = exponent q n (i+j) := (hadd i j).symm
    _ = exponent q n ((i+j)%n + n*((i+j)/n)) := by rw [Nat.mod_add_div]
    _ = exponent q n ((i+j)%n) := hmultiple _ _