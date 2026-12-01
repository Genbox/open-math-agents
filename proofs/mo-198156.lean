import OMAStatements.S_mo_198156
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_198156.main := by
  constructor
  · intro ⟨x,y⟩ ⟨u,v⟩ h
    simp only [Prod.mk.injEq, neg_inj] at h
    exact Prod.ext h.1 h.2
  · intro x y hc
    constructor
    · nlinarith
    · constructor
      · intro h
        have hy : y=0 := by linarith
        have hx : (x-1)*(x+1)=0 := by nlinarith [hc]
        refine ⟨?_, hy⟩
        rcases mul_eq_zero.mp hx with hx | hx
        · left; linarith
        · right; linarith
      · rintro ⟨_,hy⟩
        rw [hy]; simp