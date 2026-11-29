import OMAStatements.S_arxiv_2611_10645
import Mathlib
open OMA.S_arxiv_2611_10645

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_10645.main := by
  intro H _ _ z y A
  have he (x : H) : z+(y+x) ∈ A.image (fun w => y+w) ↔ z+x ∈ A := by
    rw [show z+(y+x) = y+(z+x) by ac_rfl]
    simp
  unfold correlation
  rw [Finset.filter_image, Finset.card_image_of_injective _ (show Function.Injective (fun x : H => y+x) from fun a b h => add_left_cancel h)]
  congr 1
  ext x
  simp only [Finset.mem_filter, he]