import OMAStatements.S_mo_412192
import Mathlib


theorem OMA.solution : type_of% @OMA.S_mo_412192.main := by
  refine ⟨by norm_num, ?_⟩
  intro p hp
  have h : (162000 : ℕ) = 2 ^ 4 * 3 ^ 4 * 5 ^ 3 := by norm_num
  constructor
  · intro hd
    rw [h] at hd
    rcases (Nat.Prime.dvd_mul hp).1 hd with h1 | h1
    · rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | h2
      · left; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h2)
      · right; left; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 (hp.dvd_of_dvd_pow h2)
    · right; right; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).1 (hp.dvd_of_dvd_pow h1)
  · rintro (rfl | rfl | rfl) <;> norm_num

