import OMAStatements.S_arxiv_2611_24275
import Mathlib

open OMA.S_arxiv_2611_24275

private theorem reduceExponent {R : Type} [Monoid R] (x : R) (n m : ℕ)
    (h : x ^ m = 1) : x ^ n = x ^ (n % m) := by
  calc
    x ^ n = x ^ (n % m + m * (n / m)) :=
      congrArg (x ^ ·) (Nat.mod_add_div n m).symm
    _ = x ^ (n % m) := by rw [pow_add, pow_mul, h, one_pow, mul_one]

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_24275.main := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · rw [← ZMod.natCast_eq_zero_iff]
    simp only [candidate, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have h : (27 : ZMod 3) = 0 := by decide
    rw [h, zero_mul, zero_add]
    decide
  · rw [← ZMod.natCast_eq_zero_iff]
    simp only [candidate, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [reduceExponent (2 : ZMod 5) n 4 (by decide)]
    have h : ∀ r : Fin 4, (27 : ZMod 5) * 2 ^ r.val + 1 = 0 ↔ r.val = 1 := by decide
    exact h ⟨n % 4, Nat.mod_lt _ (by decide)⟩
  · rw [← ZMod.natCast_eq_zero_iff]
    simp only [candidate, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [reduceExponent (2 : ZMod 17) n 8 (by decide)]
    have h : ∀ r : Fin 8, (27 : ZMod 17) * 2 ^ r.val + 1 ≠ 0 := by decide
    exact h ⟨n % 8, Nat.mod_lt _ (by decide)⟩