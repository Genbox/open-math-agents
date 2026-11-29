import OMAStatements.S_mo_450484
import Mathlib

namespace OMA.P450484
open OMA.S_mo_450484

def chk : ℕ → ℕ → Bool
  | 0, q => q == 1
  | f + 1, q => if q == 1 then true else if q % 2 == 0 then chk f (q / 2)
      else if q % 3 == 0 then chk f (q / 3) else false

theorem chk_sound : ∀ (f q : ℕ), 0 < q → chk f q = true → ∃ i j : ℕ, q = 2 ^ i * 3 ^ j := by
  intro f
  induction f with
  | zero =>
    intro q hq h
    simp [chk] at h
    exact ⟨0, 0, by simp [h]⟩
  | succ f ih =>
    intro q hq h
    simp only [chk] at h
    by_cases h1 : q = 1
    · exact ⟨0, 0, by simp [h1]⟩
    · by_cases h2 : q % 2 = 0
      · have h' : chk f (q / 2) = true := by simpa [h1, h2] using h
        obtain ⟨i, j, e⟩ := ih (q / 2) (by omega) h'
        have hq2 : q = 2 * (q / 2) := by omega
        refine ⟨i + 1, j, ?_⟩
        rw [hq2, e]; ring
      · by_cases h3 : q % 3 = 0
        · have h' : chk f (q / 3) = true := by simpa [h1, h2, h3] using h
          obtain ⟨i, j, e⟩ := ih (q / 3) (by omega) h'
          have hq3 : q = 3 * (q / 3) := by omega
          refine ⟨i, j + 1, ?_⟩
          rw [hq3, e]; ring
        · simp [h1, h2, h3] at h

theorem fin_check : ∀ m ∈ Finset.range 40, ∀ n ∈ Finset.range 40, 1 ≤ m → 1 ≤ n → m + n ≤ 40 →
    sfac a (m + n) % (sfac a m * sfac a n) = 0 ∧
    chk 600 (sfac a (m + n) / (sfac a m * sfac a n)) = true := by decide +kernel

theorem b_check : ¬ (sfac b 2 * sfac b 15 ∣ sfac b 17) := by
  rw [Nat.dvd_iff_mod_eq_zero]; decide +kernel

end OMA.P450484

open OMA.S_mo_450484 OMA.P450484 in
theorem OMA.solution : type_of% @OMA.S_mo_450484.main := by
  refine ⟨?_, b_check⟩
  intro m n hm hn hmn
  obtain ⟨h1, h2⟩ := fin_check m (Finset.mem_range.2 (by omega)) n (Finset.mem_range.2 (by omega)) hm hn hmn
  have hpos : 0 < sfac a (m + n) / (sfac a m * sfac a n) := by
    rcases Nat.eq_zero_or_pos (sfac a (m + n) / (sfac a m * sfac a n)) with h0 | h0
    · rw [h0] at h2
      exact absurd h2 (by decide +kernel)
    · exact h0
  refine ⟨Nat.dvd_of_mod_eq_zero h1, ?_⟩
  exact chk_sound 600 _ hpos h2
