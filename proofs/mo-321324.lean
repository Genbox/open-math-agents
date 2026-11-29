import OMAStatements.S_mo_321324
import Mathlib

open OMA.S_mo_321324

namespace am17_321324

lemma dstep (x k : ℕ) :
    x * x.descFactorial k = x.descFactorial (k + 1) + k * x.descFactorial k := by
  by_cases h : k ≤ x
  · rw [Nat.descFactorial_succ]
    rw [← add_mul, show x - k + k = x by omega]
  · have : x.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    have h2 : x.descFactorial (k + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    simp [this, h2]

lemma key (x : ℕ) : ∀ n : ℕ,
    ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecond n k * x.descFactorial k = x ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ' _ (n + 1)]
    simp only [Nat.stirlingSecond_succ_zero, zero_mul, add_zero, Nat.stirlingSecond_succ_succ]
    have h1 : ∑ k ∈ Finset.range (n + 1), ((k + 1) * Nat.stirlingSecond n (k + 1) + Nat.stirlingSecond n k) * x.descFactorial (k + 1)
        = ∑ k ∈ Finset.range (n + 1), (k + 1) * Nat.stirlingSecond n (k + 1) * x.descFactorial (k + 1)
          + ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecond n k * x.descFactorial (k + 1) := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intros; ring
    rw [h1]
    have h2 : ∑ k ∈ Finset.range (n + 1), (k + 1) * Nat.stirlingSecond n (k + 1) * x.descFactorial (k + 1)
        = ∑ k ∈ Finset.range (n + 1), k * Nat.stirlingSecond n k * x.descFactorial k := by
      have e1 := Finset.sum_range_succ' (fun k => k * Nat.stirlingSecond n k * x.descFactorial k) (n + 1)
      have e2 := Finset.sum_range_succ (fun k => k * Nat.stirlingSecond n k * x.descFactorial k) (n + 1)
      have z : Nat.stirlingSecond n (n + 1) = 0 := Nat.stirlingSecond_eq_zero_of_lt (by omega)
      simp only [z, mul_zero, zero_mul, add_zero] at e1 e2
      rw [e2] at e1
      exact e1.symm
    rw [h2, pow_succ, ← ih, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have := dstep x k
    calc _ = Nat.stirlingSecond n k * (x.descFactorial (k + 1) + k * x.descFactorial k) := by ring
      _ = Nat.stirlingSecond n k * (x * x.descFactorial k) := by rw [this]
      _ = _ := by ring

end am17_321324

theorem OMA.solution : type_of% @OMA.S_mo_321324.main := by
  intro n hn
  have h := am17_321324.key n n
  have h0 : ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecond n k * n.descFactorial k
      = ∑ k ∈ Finset.Icc 1 n, n.choose k * (k.factorial * Nat.stirlingSecond n k) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.stirlingSecond_succ_zero]
    simp only [zero_mul, zero_add]
    apply Finset.sum_congr rfl
    intro k _
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    ring
  rw [← h0, h]
