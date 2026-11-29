import OMAStatements.S_arxiv_2610_15826
import Mathlib
open OMA.S_arxiv_2610_15826

private theorem reps_inv {G : Type*} [Group G] [DecidableEq G]
    (S T : Finset G) (g : G) :
    reps (T.image Inv.inv) (S.image Inv.inv) g = reps S T g⁻¹ := by
  classical
  unfold reps
  apply Finset.card_bij (fun x _ => (x.2⁻¹, x.1⁻¹))
  · intro x hx
    rcases x with ⟨x1,x2⟩
    rw [Finset.mem_filter, Finset.mem_product] at hx
    simp only [Prod.fst, Prod.snd, Finset.mem_image] at hx
    rw [Finset.mem_filter, Finset.mem_product]
    simp only [Prod.fst, Prod.snd]
    rcases hx with ⟨⟨⟨y,hy,hyx⟩, ⟨z,hz,hzx⟩⟩, h⟩
    subst x1
    subst x2
    simp only [inv_inv]
    refine ⟨⟨hz, hy⟩, ?_⟩
    have := congrArg Inv.inv h
    simpa [mul_inv_rev] using this
  · intro x hx y hy hxy
    cases x with
    | mk x1 x2 =>
      cases y with
      | mk y1 y2 =>
        simp only [Prod.mk.injEq, inv_inj] at hxy
        simp only [Prod.mk.injEq]
        exact ⟨hxy.2, hxy.1⟩
  · intro y hy
    rcases y with ⟨y1,y2⟩
    rw [Finset.mem_filter, Finset.mem_product] at hy
    simp only [Prod.fst, Prod.snd] at hy
    refine ⟨(y2⁻¹,y1⁻¹), ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_product]
      simp only [Prod.fst, Prod.snd, Finset.mem_image]
      refine ⟨⟨⟨y2,hy.1.2,rfl⟩,⟨y1,hy.1.1,rfl⟩⟩, ?_⟩
      have := congrArg Inv.inv hy.2
      simpa [mul_inv_rev] using this
    · simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_15826.main := by
  intro G inst de S T s t lam mu
  have hcard (U : Finset G) : (U.image Inv.inv).card = U.card := by
    simp [Finset.card_image_iff, inv_injective]
  have hr (U V : Finset G) (g : G) :
      reps (V.image Inv.inv) (U.image Inv.inv) g = reps U V g⁻¹ := reps_inv U V g
  constructor
  · rintro ⟨hs, ht, h⟩
    refine ⟨by simpa [hcard] using ht, by simpa [hcard] using hs, ?_⟩
    intro g
    rw [hr, h]
    simp
  · rintro ⟨ht, hs, h⟩
    refine ⟨by simpa [hcard] using hs, by simpa [hcard] using ht, ?_⟩
    intro g
    have hh := h g⁻¹
    rw [hr] at hh
    simpa using hh