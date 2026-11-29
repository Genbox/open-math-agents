import OMAStatements.S_arxiv_2610_15777
import Mathlib
open OMA.S_arxiv_2610_15777

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_15777.main := by
  intro G _ _ _ A B C h
  constructor
  · intro b hb c hc a ha hcycle
    apply h a ha b hb c hc
    calc
      a*b*c = a*(b*c*a)*a⁻¹ := by group
      _ = 1 := by rw [hcycle]; group
  constructor
  · constructor
    · intro x hx y hy z hz hxyz
      obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
      apply h a ha b hb c hc
      have hv := congrArg Inv.inv hxyz
      simpa [mul_inv_rev, mul_assoc] using hv
    · simp [Finset.card_image_iff, inv_injective]
  · intro a b c ha hb hc
    obtain ⟨A',hA,hAc⟩ := Finset.exists_subset_card_eq ha
    obtain ⟨B',hB,hBc⟩ := Finset.exists_subset_card_eq hb
    obtain ⟨C',hC,hCc⟩ := Finset.exists_subset_card_eq hc
    refine ⟨A',B',C',hAc,hBc,hCc,?_⟩
    intro x hx y hy z hz
    exact h x (hA hx) y (hB hy) z (hC hz)