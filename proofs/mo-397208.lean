import OMAStatements.S_mo_397208
import Mathlib

open OMA.S_mo_397208

namespace OMA.P397208

lemma fin : (List.range 13).all (fun n => n < 1 ||
    decide (a n = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (n - i), a i * a j * a (n - 1 - i - j))) = true := by
  decide +kernel

end OMA.P397208

open OMA.P397208 in
theorem OMA.solution : type_of% @OMA.S_mo_397208.main := by
  intro n h1 h2
  have t := List.all_eq_true.mp fin n (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at t
  rcases t with t | t
  · omega
  · exact t
