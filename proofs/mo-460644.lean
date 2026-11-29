import OMAStatements.S_mo_460644
import Mathlib

open OMA.S_mo_460644

namespace OMA.P460644

lemma a_even (n : ℕ) : a (2 * n) = a n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp [a]
  · have : Nat.digits 2 (2 * n) = 0 :: Nat.digits 2 n := by
      rw [Nat.digits_def' (by norm_num) (by omega)]
      simp [Nat.mul_mod_right]
    unfold a
    rw [this]
    cases hd : Nat.digits 2 n with
    | nil => simp
    | cons x xs => simp [List.zipWith_cons_cons]

lemma a_odd (n : ℕ) : a (2 * n + 1) = n % 2 + a n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp [a]
  · have : Nat.digits 2 (2 * n + 1) = 1 :: Nat.digits 2 n := by
      rw [Nat.digits_def' (by norm_num) (by omega)]
      have h1 : (2 * n + 1) % 2 = 1 := by omega
      have h2 : (2 * n + 1) / 2 = n := by omega
      rw [h1, h2]
    have hh : Nat.digits 2 n = (n % 2) :: Nat.digits 2 (n / 2) :=
      Nat.digits_def' (by norm_num) h
    unfold a
    rw [this]
    rw [hh]
    simp [List.zipWith_cons_cons]

end OMA.P460644

open OMA.P460644 in
theorem OMA.solution : type_of% @OMA.S_mo_460644.main := by
  intro n
  constructor
  · simp [WS, a_even]
  · simp only [WS, a_odd, pow_add]
    congr 1
    rcases Nat.even_or_odd n with h | h
    · rw [h.neg_one_pow, Nat.even_iff.mp h]; simp
    · rw [h.neg_one_pow, Nat.odd_iff.mp h]; simp
