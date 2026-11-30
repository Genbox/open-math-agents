import OMAStatements.S_mo_145391
import Mathlib

open OMA.S_mo_145391

theorem OMA.solution : type_of% @OMA.S_mo_145391.main := by
  intro V W X _ _ G H K f π choices h1 h2
  rw [Finset.all_card_le_biUnion_card_iff_exists_injective]
  constructor
  · rintro ⟨g, hg, hgc⟩
    refine ⟨⟨g, fun {u v} huv => h2 u v huv _ (hgc u) _ (hgc v)⟩, hg, hgc, fun v => h1 v _ (hgc v)⟩
  · rintro ⟨g, hg, hgc, _⟩
    exact ⟨g, hg, hgc⟩
