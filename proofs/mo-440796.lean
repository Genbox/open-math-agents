import OMAStatements.S_mo_440796
import Mathlib

open OMA.S_mo_440796

theorem hN (n k : ℕ) (h : k ≤ n) :
    N n k = (n.factorial : ℚ) * ((n + 1).factorial : ℚ) /
      ((k.factorial : ℚ) * ((k + 1).factorial : ℚ) * ((n - k).factorial : ℚ) *
        ((n + 1 - k).factorial : ℚ)) := by
  unfold N
  rw [if_pos h, Nat.cast_choose ℚ h, Nat.cast_choose ℚ (by omega : k ≤ n + 1)]
  rw [Nat.factorial_succ k]
  have h1 : (k.factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((n - k).factorial : ℚ) ≠ 0 := by positivity
  have h3 : ((n + 1 - k).factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_440796.main := by
  refine ⟨?_, ?_⟩
  · intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [N]
    · simp [N, Nat.pos_iff_ne_zero.1 hk]
  · have a0 : ∀ n, N n 0 = 1 := by intro n; simp [N]
    have a1 : ∀ m : ℕ, N (m + 1) 1 = ((m : ℚ) + 1) * ((m : ℚ) + 2) / 2 := by
      intro m
      simp [N, Nat.choose_one_right]
      ring
    intro n k
    by_cases hk : k ≤ n + 1
    · obtain ⟨j, hj⟩ : ∃ j, n + 1 = k + j := ⟨n + 1 - k, by omega⟩
      rcases j with _ | j
      · -- k = n + 1
        obtain rfl : k = n + 1 := by omega
        have e1 : N n (n + 1 + 1) = 0 := by simp [N]
        have e2 : N n (n + 1) = 0 := by simp [N]
        rw [e1, e2, if_neg (by omega), Nat.add_sub_cancel, hN (n + 1) (n + 1) le_rfl, hN n n le_rfl]
        rw [show 2 * (n + 1) + 2 - (n + 1) = n + 3 by omega,
          show n + 1 - (n + 1) = 0 by omega, show n + 1 + 1 - (n + 1) = 1 by omega,
          show n - n = 0 by omega, show n + 1 - n = 1 by omega]
        have h1 : ((n + 1).factorial : ℚ) ≠ 0 := by positivity
        have h2 : ((n + 1 + 1).factorial : ℚ) ≠ 0 := by positivity
        have h3 : (n.factorial : ℚ) ≠ 0 := by positivity
        simp
        left
        rw [div_self (by positivity), div_self (by positivity)]
      · rcases k with _ | a
        · rcases n with _ | m
          · simp [N, Nat.choose]
            try norm_num
          · rw [a0, a0, a1]
            simp only [if_true, Nat.cast_choose_two]
            push_cast
            norm_num
            ring
        · -- generic-ish: k = a + 1, j = j + 1
          obtain rfl : n = a + j + 1 := by omega
          rcases j with _ | c
          · simp only [Nat.add_zero]
            rw [if_neg (by omega), Nat.add_sub_cancel]
            rw [show N (a + 1) (a + 1 + 1) = 0 by simp [N]]
            rw [hN (a + 1 + 1) (a + 1) (by omega), hN (a + 1) a (by omega),
              hN (a + 1) (a + 1) (by omega)]
            simp only [show a + 1 + 1 - (a + 1) = 1 by omega, show a + 1 + 1 + 1 - (a + 1) = 2 by omega,
              show a + 1 - a = 1 by omega, show a + 1 + 1 - a = 2 by omega,
              show a + 1 - (a + 1) = 0 by omega,
              show 2 * (a + 1 + 1) + 2 - (a + 1) = a + 5 by omega]
            rw [Nat.cast_choose_two, Nat.cast_choose_two]
            simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
              Nat.cast_succ, Nat.factorial_zero, Nat.factorial_one]
            have h1 : (a.factorial : ℚ) ≠ 0 := by positivity
            field_simp
            push_cast
            ring
          · have e : a + (c + 1) + 1 = a + c + 2 := by omega
            rw [e, if_neg (by omega), Nat.add_sub_cancel]
            rw [hN (a + c + 2 + 1) (a + 1) (by omega), hN (a + c + 2) a (by omega),
              hN (a + c + 2) (a + 1) (by omega), hN (a + c + 2) (a + 1 + 1) (by omega)]
            simp only [show a + c + 2 + 1 - (a + 1) = c + 2 by omega, show a + c + 2 + 1 + 1 - (a + 1) = c + 3 by omega,
              show a + c + 2 - a = c + 2 by omega, show a + c + 2 + 1 - a = c + 3 by omega,
              show a + c + 2 - (a + 1) = c + 1 by omega, show a + c + 2 + 1 - (a + 1) = c + 2 by omega,
              show a + c + 2 - (a + 1 + 1) = c by omega, show a + c + 2 + 1 - (a + 1 + 1) = c + 1 by omega,
              show 2 * (a + c + 2 + 1) + 2 - (a + 1) = a + 2 * c + 7 by omega]
            rw [show a + c + 2 + 3 = a + c + 5 by omega]
            rw [Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_choose_two]
            simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
              Nat.cast_succ]
            have h1 : (a.factorial : ℚ) ≠ 0 := by positivity
            have h2 : (c.factorial : ℚ) ≠ 0 := by positivity
            have h3 : ((a + c).factorial : ℚ) ≠ 0 := by positivity
            field_simp
            ring
    · have h1 : N (n + 1) k = 0 := by simp [N]; omega
      have h2 : N n (k - 1) = 0 := by simp [N]; omega
      have h3 : N n k = 0 := by simp [N]; omega
      have h4 : N n (k + 1) = 0 := by simp [N]; omega
      rw [h1, h2, h3, h4]; simp
