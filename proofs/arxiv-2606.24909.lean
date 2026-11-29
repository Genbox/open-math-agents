import OMAStatements.S_arxiv_2606_24909
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_24909.main := by
  intro I X chart theory hsub hcompat j
  ext x
  constructor
  · rintro ⟨hx, hj⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    have h : x ∈ theory j ∩ chart i := by rw [← hcompat i j]; exact ⟨hi, hj⟩
    exact h.1
  · intro hx
    exact ⟨Set.mem_iUnion.mpr ⟨j, hx⟩, hsub j hx⟩