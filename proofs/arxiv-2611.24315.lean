import OMAStatements.S_arxiv_2611_24315
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_24315.main := by
  intro n hn h
  rcases h with ho | h4
  · obtain ⟨k, hk⟩ := ho
    refine ⟨k+1, k, ?_⟩
    rw [hk]
    push_cast
    ring
  · obtain ⟨k, hk⟩ := h4
    cases k with
    | zero => simp at hk; omega
    | succ k =>
      refine ⟨k+2, k, ?_⟩
      rw [hk]
      push_cast
      ring