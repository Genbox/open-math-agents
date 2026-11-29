import OMAStatements.S_arxiv_2606_01917
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_01917.main := by
  intro S _ _ E hE hl hr
  obtain ⟨e, he⟩ := hE
  have hleft (x : S) : e*x=x := by
    have hm : e*x ∈ E.image (fun y => y*x) := Finset.mem_image.mpr ⟨e, he, rfl⟩
    simpa [hl x] using hm
  have hright (x : S) : x*e=x := by
    have hm : x*e ∈ E.image (fun y => x*y) := Finset.mem_image.mpr ⟨e, he, rfl⟩
    simpa [hr x] using hm
  refine ⟨e, ?_, fun x => ⟨hleft x, hright x⟩⟩
  ext x
  constructor
  · intro hx
    have hm : x*e ∈ E.image (fun y => y*e) := Finset.mem_image.mpr ⟨x, hx, rfl⟩
    simpa [hl e, hright x] using hm
  · intro hx
    have : x=e := Finset.mem_singleton.mp hx
    simpa [this] using he