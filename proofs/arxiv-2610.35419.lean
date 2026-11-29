import OMAStatements.S_arxiv_2610_35419
import Mathlib

open Finset OMA.S_arxiv_2610_35419

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_35419.main := by
  intro V instF instD E f
  classical
  simp only [net, Finset.sum_sub_distrib]
  have hi : (∑ v, ∑ e ∈ E, if e.2 = v then f e else 0) = ∑ e ∈ E, f e := by
    rw [Finset.sum_comm]
    simp
  have ho : (∑ v, ∑ e ∈ E, if e.1 = v then f e else 0) = ∑ e ∈ E, f e := by
    rw [Finset.sum_comm]
    simp
  rw [hi, ho, sub_self]