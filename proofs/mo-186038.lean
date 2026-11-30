import OMAStatements.S_mo_186038
import Mathlib

open OMA.S_mo_186038

theorem OMA.solution : type_of% @OMA.S_mo_186038.main := by
  refine ⟨fun x => x.Finite, ?_, ?_⟩
  · intro block x y hxy h
    have hb : (↑block : Set ℕ).Finite := block.finite_toSet
    apply propext
    constructor
    · intro hx
      refine (hx.union hb).subset ?_
      intro n hn
      by_cases hnb : n ∈ block
      · exact Or.inr hnb
      · exact Or.inl ((h n hnb).mpr hn)
    · intro hy
      exact hy.subset hxy
  · intro h
    have := h ∅ Set.univ (Set.empty_subset _)
    have h2 : (Set.univ : Set ℕ).Finite := by
      have : (∅ : Set ℕ).Finite = (Set.univ : Set ℕ).Finite := this
      rw [← this]; exact Set.finite_empty
    exact Set.infinite_univ h2
