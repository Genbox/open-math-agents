import OMAStatements.S_oeis_a190302
import Mathlib

namespace OMA.S_oeis_a190302

lemma exists_small (n : ℕ) (hn : 0 < n) : ∃ m : ℕ, m < 6 ∧ 0 < m ∧ BeginsWithOne (m * n) := by
  have h1 : 10 ^ (Nat.log 10 n) ≤ n := Nat.pow_log_le_self 10 hn.ne'
  have h2 : n < 10 ^ (Nat.log 10 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  set k := Nat.log 10 n
  have hp : 10 ^ (k + 1) = 10 * 10 ^ k := by ring
  rw [hp] at h2
  by_cases a : n < 2 * 10 ^ k
  · exact ⟨1, by norm_num, by norm_num, k, by omega, by omega⟩
  by_cases b : n < 4 * 10 ^ k
  · refine ⟨5, by norm_num, by norm_num, k + 1, ?_, ?_⟩ <;> rw [hp] <;> omega
  by_cases c : n < 5 * 10 ^ k
  · refine ⟨3, by norm_num, by norm_num, k + 1, ?_, ?_⟩ <;> rw [hp] <;> omega
  · refine ⟨2, by norm_num, by norm_num, k + 1, ?_, ?_⟩ <;> rw [hp] <;> omega

end OMA.S_oeis_a190302

theorem OMA.solution : type_of% @OMA.S_oeis_a190302.main := by
  intro n hn
  classical
  have hex : ∃ m : ℕ, 0 < m ∧ OMA.S_oeis_a190302.BeginsWithOne (m * n) := by
    obtain ⟨m, _, h0, h⟩ := OMA.S_oeis_a190302.exists_small n hn
    exact ⟨m, h0, h⟩
  refine ⟨Nat.find hex, ⟨Nat.find_spec hex, fun m hm => Nat.find_min' hex hm⟩, ?_⟩
  obtain ⟨m, hm6, h0, h⟩ := OMA.S_oeis_a190302.exists_small n hn
  exact lt_of_le_of_lt (Nat.find_min' hex ⟨h0, h⟩) hm6
