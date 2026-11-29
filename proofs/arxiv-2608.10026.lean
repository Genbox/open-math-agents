import OMAStatements.S_arxiv_2608_10026
import Mathlib
open OMA.S_arxiv_2608_10026

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_10026.main := by
  intro S _ f hmod
  constructor
  · intro x y hx hy
    have he : f x = f y := le_antisymm (hx y) (hy x)
    have h1 := hx (x ⊓ y)
    have h2 := hx (x ⊔ y)
    have hm := hmod x y
    have hmeet : f (x ⊓ y) = f x := by linarith
    have hjoin : f (x ⊔ y) = f x := by linarith
    constructor <;> intro z
    · rw [hmeet]; exact hx z
    · rw [hjoin]; exact hx z
  · intro a b x y ha hb hmeet hjoin
    have he : f a = f b := le_antisymm (ha b) (hb a)
    have h1 := ha x
    have h2 := ha y
    have hm := hmod x y
    rw [hmeet, hjoin] at hm
    have hx : f x = f a := by linarith
    have hy : f y = f a := by linarith
    constructor <;> intro z
    · rw [hx]; exact ha z
    · rw [hy]; exact ha z