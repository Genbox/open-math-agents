import OMAStatements.S_mo_296667
import Mathlib

namespace OMA.P296667

theorem aux : ∀ n : ℕ, ∃ e : ℕ → ℤ, (∀ i, e i = 1 ∨ e i = -1) ∧
    ∑ i ∈ Finset.range n, e i * ((i : ℤ) + 1) = ((n * (n + 1) / 2 : ℕ) % 2 : ℕ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 4
    · interval_cases n
      · exact ⟨fun _ => 1, fun _ => Or.inl rfl, by simp⟩
      · exact ⟨fun _ => 1, fun _ => Or.inl rfl, by simp⟩
      · exact ⟨fun i => if i = 0 then -1 else 1, fun i => by by_cases h : i = 0 <;> simp [h], by
          simp [Finset.sum_range_succ]⟩
      · exact ⟨fun i => if i = 2 then -1 else 1, fun i => by by_cases h : i = 2 <;> simp [h], by
          simp [Finset.sum_range_succ]⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      obtain ⟨e, he, hs⟩ := ih m (by omega)
      refine ⟨fun i => if i = m then 1 else if i = m + 1 then -1 else if i = m + 2 then -1
        else if i = m + 3 then 1 else e i, fun i => ?_, ?_⟩
      · by_cases h0 : i = m <;> by_cases h1 : i = m + 1 <;> by_cases h2 : i = m + 2 <;>
          by_cases h3 : i = m + 3 <;> simp [h0, h1, h2, h3, he i]
      · have hr : ∑ i ∈ Finset.range m, (if i = m then (1:ℤ) else if i = m + 1 then -1
            else if i = m + 2 then -1 else if i = m + 3 then 1 else e i) * ((i : ℤ) + 1)
            = ∑ i ∈ Finset.range m, e i * ((i : ℤ) + 1) := by
          apply Finset.sum_congr rfl
          intro i hi
          have := Finset.mem_range.mp hi
          have a : i ≠ m := by omega
          have b : i ≠ m + 1 := by omega
          have c : i ≠ m + 2 := by omega
          have d : i ≠ m + 3 := by omega
          simp [a, b, c, d]
        rw [show m + 4 = m + 1 + 1 + 1 + 1 by ring]
        simp only [Finset.sum_range_succ]
        have h4' : (m + 1 + 1 + 1 + 1) * (m + 1 + 1 + 1 + 1 + 1) / 2 = m * (m + 1) / 2 + 4 * m + 10 := by
          have : (m + 1 + 1 + 1 + 1) * (m + 1 + 1 + 1 + 1 + 1) = m * (m + 1) + 2 * (4 * m + 10) := by ring
          omega
        rw [hr, hs, h4']
        have a1 : ¬ (m + 1 = m) := by omega
        have a2 : ¬ (m + 2 = m) := by omega
        have a3 : ¬ (m + 3 = m) := by omega
        push_cast
        simp only [a1, a2, a3, if_false, if_true]
        omega

end OMA.P296667

open OMA.S_mo_296667 in
theorem OMA.solution : type_of% @OMA.S_mo_296667.main := by
  intro n _
  exact OMA.P296667.aux n

