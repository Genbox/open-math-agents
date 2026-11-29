import OMAStatements.S_arxiv_2611_28659
import Mathlib

open OMA.S_arxiv_2611_28659

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_28659.main := by
  intro G _ a b S h
  let c := conjugate a b
  let T := b '' S
  have hconj (g : G) : c (b g) = b (a g) := by
    simp [c, conjugate]
  have hm (g : G) : b g ∈ T ↔ g ∈ S := by
    constructor
    · rintro ⟨x, hx, he⟩
      exact b.injective he ▸ hx
    · exact fun hg => ⟨g, hg, rfl⟩
  have hadj (g k : G) : c (b g)⁻¹ * b k ∈ T ↔ a g⁻¹ * k ∈ S := by
    rw [← map_inv, hconj, ← map_mul, hm]
  have hc : Valid c T := by
    constructor
    · intro g
      obtain ⟨x, rfl⟩ := b.surjective g
      rw [hconj, hconj, h.involution]
    · intro g
      obtain ⟨x, rfl⟩ := b.surjective g
      exact fun hh => h.loopless x ((hadj x x).mp hh)
    · intro g k
      obtain ⟨x, rfl⟩ := b.surjective g
      obtain ⟨y, rfl⟩ := b.surjective k
      intro hh
      exact (hadj y x).mpr (h.symmetric x y ((hadj x y).mp hh))
  refine ⟨hc, ⟨b.toEquiv, ?_⟩, fun _ => rfl⟩
  intro x y
  exact hadj x y