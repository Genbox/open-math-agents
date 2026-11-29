import OMAStatements.S_arxiv_2609_17127
import Mathlib

open OMA.S_arxiv_2609_17127

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_17127.main := by
  intro G _ A H α β hα hA hβ
  have hc : AddSubgroup.closure (differences A) ≤ H := by
    apply (AddSubgroup.closure_le H).2
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    change a - b ∈ H
    have ha' := hA ha
    have hb' := hA hb
    change a - α ∈ H at ha'
    change b - α ∈ H at hb'
    have := H.sub_mem ha' hb'
    convert this using 1 <;> abel
  constructor
  · intro x hx
    change x - β ∈ AddSubgroup.closure (differences A)
    exact AddSubgroup.subset_closure ⟨x, hx, β, hβ, rfl⟩
  · intro x hx
    change x - β ∈ AddSubgroup.closure (differences A) at hx
    change x - α ∈ H
    have hb := hA hβ
    change β - α ∈ H at hb
    have := H.add_mem (hc hx) hb
    convert this using 1 <;> abel