import OMAStatements.S_arxiv_2610_11811
import Mathlib
open OMA.S_arxiv_2610_11811

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_11811.main := by
  classical
  intro G A inst S p a h1 ha
  constructor
  · intro hn
    by_contra he
    apply hn
    intro x
    ext g
    have hg : ¬ ∀ s ∈ S, step S p a x (s*g) = p s := by
      intro h
      exact he ⟨x, g, h⟩
    change (if (∀ s ∈ S, step S p a x (s*g) = p s) then a else step S p a x g) = _
    rw [if_neg hg]
  · rintro ⟨x, g, hg⟩ h
    have hx := congrFun (h x) g
    have hg1 := hg 1 h1
    simp only [one_mul] at hg1
    change (if (∀ s ∈ S, step S p a x (s*g) = p s) then a else step S p a x g) = _ at hx
    rw [if_pos hg] at hx
    exact ha (hx.trans hg1)