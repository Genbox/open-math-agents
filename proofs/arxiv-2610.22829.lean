import OMAStatements.S_arxiv_2610_22829
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_22829.main := by
  intro d V h
  rw [convexHull_eq_union] at h
  simp only [Set.mem_iUnion, exists_prop] at h
  obtain ⟨T, hsub, hind, hmem⟩ := h
  refine ⟨T, ?_, ?_, hmem⟩
  · simpa using hsub
  · have hcard := hind.card_le_finrank_succ
    have hdim : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : T → (Fin d → ℝ)))) ≤ d := by
      simpa using Submodule.finrank_le (vectorSpan ℝ (Set.range ((↑) : T → (Fin d → ℝ))))
    simpa using (le_trans hcard (Nat.add_le_add_right hdim 1))