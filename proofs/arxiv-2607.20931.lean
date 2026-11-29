import OMAStatements.S_arxiv_2607_20931
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_20931.main := by
  intro S mid neg zero hid hopp hneg hinv
  have hz : neg zero = zero := by
    calc
      neg zero = neg (mid zero (neg zero)) := congrArg neg (hopp zero).1.symm
      _ = mid (neg zero) (neg (neg zero)) := hneg _ _
      _ = mid (neg zero) zero := by rw [hinv]
      _ = zero := (hopp zero).2
  intro x
  constructor
  · intro hx
    calc
      x = mid x x := (hid x).symm
      _ = mid x (neg x) := by rw [hx]
      _ = zero := (hopp x).1
  · intro hx
    subst x
    exact hz