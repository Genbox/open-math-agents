import OMAStatements.S_arxiv_2607_09937
import Mathlib
open OMA.S_arxiv_2607_09937

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_09937.main := by
  constructor
  · constructor
    · intro x hx
      change x%2=1 at hx
      omega
    constructor
    · intro x hx y hy
      change x%2=1 at hx
      change y%2=1 at hy
      change (x*y)%2=1
      simp [Nat.mul_mod, hx, hy]
    · intro x hx y hy hxy
      change x%2=1 at hx
      change y%2=1 at hy
      change (x+y)%2=1 at hxy
      omega
  · intro S h hsub
    apply Set.Subset.antisymm
    · intro x hx
      change x%2=1
      by_contra hodd
      have h1 : (1 : ℕ) ∈ S := hsub (by simp [odds])
      have hnext : x+1 ∈ S := hsub (by change (x+1)%2=1; omega)
      exact h.2.2 x hx 1 h1 hnext
    · exact hsub