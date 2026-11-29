import OMAStatements.S_arxiv_2610_08889
import Mathlib
open OMA.S_arxiv_2610_08889

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_08889.main := by
  intro n i j hi hij hj
  have hs : wrap n i j ⊆ Finset.Icc 1 n := by
    intro x hx
    simp only [wrap, Finset.mem_union, Finset.mem_Icc] at hx ⊢
    omega
  have hc : Finset.Icc 1 n \ wrap n i j = Finset.Icc (i+1) (j-1) := by
    ext x
    simp only [Finset.mem_sdiff, wrap, Finset.mem_union, Finset.mem_Icc]
    omega
  constructor
  · exact hc
  · have h := Finset.sum_sdiff (f := fun x : ℕ => x) hs
    simpa [hc] using h