import OMAStatements.S_arxiv_2609_14026
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_14026.main := by
  intro I J u hbin hrect
  classical
  by_cases h : ∀ j i i', u i j = u i' j
  · exact Or.inr h
  · left
    push_neg at h
    obtain ⟨j, i, i', hij⟩ := h
    intro k x y
    have h1 := hrect i i' j x
    have h2 := hrect i i' j y
    have h3 := hrect i k j x
    have h4 := hrect i k j y
    have b1 := hbin i j
    have b2 := hbin i' j
    have b3 := hbin i x
    have b4 := hbin i' x
    have b5 := hbin i y
    have b6 := hbin i' y
    omega