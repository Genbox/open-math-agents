import OMAStatements.S_mo_320517
import Mathlib

open OMA.S_mo_320517

theorem OMA.solution : type_of% @OMA.S_mo_320517.main := by
  refine ⟨by norm_num, ?_⟩
  have key : ∀ x < 41, ∀ y < x, 2 ≤ y →
      Nat.sqrt (x ^ y + y ^ x) * Nat.sqrt (x ^ y + y ^ x) = x ^ y + y ^ x → x = 6 ∧ y = 2 := by
    decide +kernel
  intro x y hy hyx hx hs
  obtain ⟨r, hr⟩ := hs
  apply key x (by omega) y hyx hy
  rw [hr, Nat.sqrt_eq]
