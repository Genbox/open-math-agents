import OMAStatements.S_mo_289791
import Mathlib

open OMA.S_mo_289791

namespace mo289791

lemma two_sets (A B : Finset ℕ) (hA : A.card = 2) (hB : B.card = 2) :
    ∃ col : ℕ → Bool, (∀ β : Bool, ¬ ∀ x ∈ A, col x = β) ∧ (∀ β : Bool, ¬ ∀ x ∈ B, col x = β) := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hA
  obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.mp hB
  have key : ¬ ((b = c ∨ d = a) ∧ (b = d ∨ c = a) ∧ (a = c ∨ b = d) ∧ (a = d ∨ b = c)) := by
    omega
  have split : ∃ col : ℕ → Bool, col a ≠ col b ∧ col c ≠ col d := by
    by_cases h1 : (b = c ∨ d = a)
    · by_cases h2 : (b = d ∨ c = a)
      · by_cases h3 : (a = c ∨ b = d)
        · have h4 : ¬ (a = d ∨ b = c) := fun h => key ⟨h1, h2, h3, h⟩
          exact ⟨fun x => decide (x = b ∨ x = d), by simp <;> omega, by simp <;> omega⟩
        · exact ⟨fun x => decide (x = b ∨ x = c), by simp <;> omega, by simp <;> omega⟩
      · exact ⟨fun x => decide (x = a ∨ x = d), by simp <;> omega, by simp <;> omega⟩
    · exact ⟨fun x => decide (x = a ∨ x = c), by simp <;> omega, by simp <;> omega⟩
  obtain ⟨col, h1, h2⟩ := split
  refine ⟨col, ?_, ?_⟩
  · intro β h
    exact h1 (by rw [h a (by simp), h b (by simp)])
  · intro β h
    exact h2 (by rw [h c (by simp), h d (by simp)])

end mo289791

theorem OMA.solution : type_of% @OMA.S_mo_289791.main := by
  constructor
  · refine ⟨{{0, 1}, {1, 2}, {0, 2}}, by decide, by decide, ?_⟩
    intro col
    cases e0 : col 0 <;> cases e1 : col 1 <;> cases e2 : col 2 <;>
    first
    | (refine ⟨{0, 1}, by simp, true, ?_⟩; intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp [*]; done)
    | (refine ⟨{0, 1}, by simp, false, ?_⟩; intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp [*]; done)
    | (refine ⟨{1, 2}, by simp, true, ?_⟩; intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp [*]; done)
    | (refine ⟨{1, 2}, by simp, false, ?_⟩; intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp [*]; done)
    | (refine ⟨{0, 2}, by simp, true, ?_⟩; intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp [*]; done)
    | (refine ⟨{0, 2}, by simp, false, ?_⟩; intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp [*]; done)
  · rintro m ⟨F, rfl, hF, h⟩
    by_contra hlt
    have hc : F.card ≤ 2 := by omega
    have hex : ∃ A B : Finset ℕ, A.card = 2 ∧ B.card = 2 ∧ F ⊆ {A, B} := by
      interval_cases hcard : F.card
      · refine ⟨{0, 1}, {0, 1}, by decide, by decide, ?_⟩
        rw [Finset.card_eq_zero.mp hcard]; exact Finset.empty_subset _
      · obtain ⟨A, rfl⟩ := Finset.card_eq_one.mp hcard
        have := hF A (by simp)
        exact ⟨A, A, this, this, by simp⟩
      · obtain ⟨A, B, -, rfl⟩ := Finset.card_eq_two.mp hcard
        exact ⟨A, B, hF A (by simp), hF B (by simp), subset_refl _⟩
    obtain ⟨A, B, hA, hB, hsub⟩ := hex
    obtain ⟨col, h1, h2⟩ := mo289791.two_sets A B hA hB
    obtain ⟨S, hS, β, hβ⟩ := h col
    have := hsub hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · exact h1 β hβ
    · exact h2 β hβ
