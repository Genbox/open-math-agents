import OMAStatements.S_mo_362193
import Mathlib

open OMA.S_mo_362193

theorem OMA.solution : type_of% @OMA.S_mo_362193.main := by
  have h3 : ∀ p : ℕ, p < 500 → p.Prime → p % 3 = 1 →
      (2 ^ ((p - 1) / 3) % p = 1 ↔ ∃ x ∈ Finset.range 23, ∃ y ∈ Finset.range 5, p = x ^ 2 + 27 * y ^ 2) := by
    decide +kernel
  have h4 : ∀ p : ℕ, p < 500 → p.Prime → p % 4 = 1 →
      (2 ^ ((p - 1) / 4) % p = 1 ↔ ∃ x ∈ Finset.range 23, ∃ y ∈ Finset.range 4, p = x ^ 2 + 64 * y ^ 2) := by
    decide +kernel
  refine ⟨fun p hp hpr hm => ?_, fun p hp hpr hm => ?_⟩
  · rw [h3 p hp hpr hm]
    constructor
    · rintro ⟨x, -, y, -, h⟩; exact ⟨x, y, h⟩
    · rintro ⟨x, y, h⟩
      exact ⟨x, Finset.mem_range.2 (by nlinarith), y, Finset.mem_range.2 (by nlinarith), h⟩
  · rw [h4 p hp hpr hm]
    constructor
    · rintro ⟨x, -, y, -, h⟩; exact ⟨x, y, h⟩
    · rintro ⟨x, y, h⟩
      exact ⟨x, Finset.mem_range.2 (by nlinarith), y, Finset.mem_range.2 (by nlinarith), h⟩
