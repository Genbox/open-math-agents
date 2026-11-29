import OMAStatements.S_arxiv_2610_31489
import Mathlib

open Finset OMA.S_arxiv_2610_31489

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_31489.main := by
  intro V inst k E t
  classical
  constructor
  · intro hf c
    apply hf (mono k E c) (filter_subset _ _)
    refine ⟨c, ?_⟩
    intro e he
    have he' := mem_sdiff.mp he
    simp only [mono, mem_filter, not_and] at he'
    exact he'.2 he'.1
  · intro hm D hDE ⟨c, hc⟩
    have hsub : mono k E c ⊆ D := by
      intro e he
      have he' := mem_filter.mp he
      by_contra hed
      exact (hc e (mem_sdiff.mpr ⟨he'.1, hed⟩)) he'.2
    exact le_trans (hm c) (by exact_mod_cast Finset.card_le_card hsub)