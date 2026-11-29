import OMAStatements.S_arxiv_2611_25099
import Mathlib

open OMA.S_arxiv_2611_25099

private theorem mem_elements {I X : Type} [Fintype X] (G : Incidence I X) (i : I)
    (x : X) : x ∈ elements G i ↔ G.kind x = i := by
  classical
  simp [elements]

private theorem mem_residue {I X : Type} [Fintype X] (G : Incidence I X)
    (C : I → X) (i j : I) (x : X) :
    x ∈ residueElements G C i j ↔
      x ∈ elements G i ∧ ∀ k, k ≠ i → k ≠ j → G.incident x (C k) := by
  classical
  simp [residueElements]

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_25099.main := by
  classical
  intro I X _ G i j p _ hC hext hres
  constructor
  · intro hi k hki hkj x y hxi hyk
    obtain ⟨C, hCh, hCy⟩ := hext y
    have hsub : residueElements G C i j ⊆ elements G i :=
      fun z hz => ((mem_residue G C i j z).mp hz).1
    have heq : residueElements G C i j = elements G i :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hres C hCh, hi])
    have hx : x ∈ residueElements G C i j := by
      rw [heq]
      exact (mem_elements G i x).mpr hxi
    have h := ((mem_residue G C i j x).mp hx).2 k hki hkj
    rwa [← hyk, hCy] at h
  · intro h
    obtain ⟨C, hCh⟩ := hC
    have heq : residueElements G C i j = elements G i := by
      ext x
      rw [mem_residue]
      exact ⟨And.left, fun hx => ⟨hx, fun k hki hkj =>
        h k hki hkj x (C k) ((mem_elements G i x).mp hx) (hCh.1 k)⟩⟩
    rw [← heq, hres C hCh]