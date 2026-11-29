import OMAStatements.S_arxiv_2610_18463
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_18463.main := by
  intro V _ _ G f hf A hA
  have hd : Disjoint A (A.image f) := by
    apply Finset.disjoint_left.mpr
    intro x hx hxi
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hxi
    exact hA y hy (f y) hx (hf y)
  have hc : (A.image f).card = A.card := by
    exact Finset.card_image_iff.mpr (fun x hx y hy h => f.injective h)
  have h := Finset.card_le_univ (A ∪ A.image f)
  rw [Finset.card_union_of_disjoint hd, hc] at h
  omega