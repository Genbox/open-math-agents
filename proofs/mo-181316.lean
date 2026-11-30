import OMAStatements.S_mo_181316
import Mathlib

open OMA.S_mo_181316

theorem OMA.solution : type_of% @OMA.S_mo_181316.main := by
  intro n
  have heq : ((Finset.range n).product (Finset.range n)).filter
      (fun p => p.1^2 = p.2^2) = (Finset.range n).image (fun x => (x,x)) := by
    apply Finset.ext
    intro p
    rw [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_image]
    rcases p with ⟨x,y⟩
    simp only [Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx, hy⟩, h⟩
      have hxy : x = y := by nlinarith
      exact ⟨x, hx, rfl, hxy⟩
    · rintro ⟨z, hz, rfl, rfl⟩
      exact ⟨⟨hz, hz⟩, rfl⟩
  rw [heq, Finset.card_image_iff.mpr]
  · simp
  · intro x hx y hy h
    exact congrArg Prod.fst h