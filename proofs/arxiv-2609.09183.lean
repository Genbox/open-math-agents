import OMAStatements.S_arxiv_2609_09183
import Mathlib
open Finset AddChar ZMod

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_09183.main := by
  intro n _ x y
  by_cases h : x = y
  · subst y
    simp
  · simp only [h, ↓reduceIte]
    simpa only [AddChar.mulShift_apply, mul_comm] using sum_eq_zero_of_ne_one (isPrimitive_stdAddChar n (sub_ne_zero.mpr h))