import OMAStatements.S_arxiv_2610_12087
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_12087.main := by
  intro G inst k f hk hf
  constructor
  · have h := hf 1 1 (by omega) (by omega) (by simpa using hk)
    simp only [one_mul] at h
    apply mul_left_cancel (a := f 1)
    simpa using h.symm
  · intro a b ha hb hab
    have h1 := hf a b ha hb hab
    have h2 := hf b a hb ha (by simpa [mul_comm] using hab)
    rw [mul_comm b a] at h2
    exact ⟨h1.symm.trans h2, h2.symm⟩