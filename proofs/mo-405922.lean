import OMAStatements.S_mo_405922
import Mathlib

open OMA.S_mo_405922

namespace OMA.Aux405922

lemma gen (n v w : ℕ) (hw1 : 10 ^ (n - 1) ≤ w) (hw2 : w < 10 ^ n)
    (hv : (Nat.digits 10 (w ^ 2)).sum = v)
    (hub : ∀ x : ℕ, x < 10 ^ n → (Nat.digits 10 (x ^ 2)).sum ≤ v) :
    IsGreatest (digitSumSquares n) v := by
  refine ⟨⟨w, hw1, hw2, hv.symm⟩, ?_⟩
  rintro s ⟨x, -, hx, rfl⟩
  exact hub x hx

lemma ub_of_all (N v : ℕ)
    (h : (List.range N).all (fun x => decide ((Nat.digits 10 (x ^ 2)).sum ≤ v)) = true) :
    ∀ x : ℕ, x < N → (Nat.digits 10 (x ^ 2)).sum ≤ v := by
  intro x hx
  have := List.all_eq_true.mp h x (List.mem_range.mpr hx)
  simpa using this

lemma ub1 : ∀ x : ℕ, x < 10 ^ 1 → (Nat.digits 10 (x ^ 2)).sum ≤ 13 := by decide +kernel
lemma ub2 : ∀ x : ℕ, x < 10 ^ 2 → (Nat.digits 10 (x ^ 2)).sum ≤ 31 := by decide +kernel
lemma ub3 : ∀ x : ℕ, x < 10 ^ 3 → (Nat.digits 10 (x ^ 2)).sum ≤ 46 := by decide +kernel
lemma ub4 : ∀ x : ℕ, x < 10 ^ 4 → (Nat.digits 10 (x ^ 2)).sum ≤ 63 :=
  ub_of_all _ _ (by decide +kernel)

end OMA.Aux405922

theorem OMA.solution : type_of% @OMA.S_mo_405922.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact OMA.Aux405922.gen 1 13 7 (by norm_num) (by norm_num) (by decide +kernel) OMA.Aux405922.ub1
  · exact OMA.Aux405922.gen 2 31 83 (by norm_num) (by norm_num) (by decide +kernel) OMA.Aux405922.ub2
  · exact OMA.Aux405922.gen 3 46 836 (by norm_num) (by norm_num) (by decide +kernel) OMA.Aux405922.ub3
  · exact OMA.Aux405922.gen 4 63 8937 (by norm_num) (by norm_num) (by decide +kernel) OMA.Aux405922.ub4
