import OMAStatements.S_mo_403375
import Mathlib

open OMA.S_mo_403375

namespace OMA.Aux403375

lemma tri_iff (x : ℕ) : (∃ k : ℕ, x = k * (k + 1) / 2) ↔
    Nat.sqrt (8 * x + 1) * Nat.sqrt (8 * x + 1) = 8 * x + 1 := by
  rw [← Nat.exists_mul_self]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨2 * k + 1, ?_⟩
    have h2 : 2 * (k * (k + 1) / 2) = k * (k + 1) := by
      have : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
      omega
    nlinarith [h2]
  · rintro ⟨s, hs⟩
    have hodd : s % 2 = 1 := by
      have : (s * s) % 2 = 1 := by omega
      rcases Nat.mod_two_eq_zero_or_one s with h | h
      · have : (s * s) % 2 = 0 := by simp [Nat.mul_mod, h]
        omega
      · exact h
    obtain ⟨k, rfl⟩ : ∃ k, s = 2 * k + 1 := ⟨s / 2, by omega⟩
    refine ⟨k, ?_⟩
    have : k * (k + 1) = 2 * x := by nlinarith [hs]
    omega

lemma check : ∀ n : Fin 301, 3 ≤ n.val →
    ¬ (Nat.sqrt (8 * (2 ^ n.val - n.val) + 1) * Nat.sqrt (8 * (2 ^ n.val - n.val) + 1) = 8 * (2 ^ n.val - n.val) + 1) ∧
    ¬ (Nat.sqrt (8 * (2 ^ n.val + n.val) + 1) * Nat.sqrt (8 * (2 ^ n.val + n.val) + 1) = 8 * (2 ^ n.val + n.val) + 1) := by
  decide +kernel

end OMA.Aux403375

theorem OMA.solution : type_of% @OMA.S_mo_403375.main := by
  intro n h3 h300
  rw [OMA.Aux403375.tri_iff, OMA.Aux403375.tri_iff]
  exact OMA.Aux403375.check ⟨n, by omega⟩ h3
