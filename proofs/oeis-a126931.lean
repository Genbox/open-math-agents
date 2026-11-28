import OMAStatements.S_oeis_a126931
import Mathlib

namespace OMA.S_oeis_a126931
open PowerSeries

noncomputable def A : ℚ⟦X⟧ := PowerSeries.mk fun n => (a n : ℚ)

lemma coeff_A (n : ℕ) : coeff n A = (a n : ℚ) := by simp [A]

lemma coeff_sq (m : ℕ) :
    coeff m (A ^ 2) = ∑ k ∈ Finset.range (m + 1), (a k : ℚ) * a (m - k) := by
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [coeff_A]

lemma rec_q (n : ℕ) :
    (a (n + 2) : ℚ) = 6 * a (n + 1) - 3 * coeff (n + 1) (A ^ 2) + 10 * coeff n (A ^ 2) := by
  rw [coeff_sq, coeff_sq]
  have h : a (n + 2) = 6 * a (n + 1) - 3 * ∑ k ∈ Finset.range (n + 2), a k * a (n + 1 - k)
      + 10 * ∑ k ∈ Finset.range (n + 1), a k * a (n - k) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => a k * a (n + 1 - k)) (n + 2),
      ← Fin.sum_univ_eq_sum_range (fun k => a k * a (n - k)) (n + 1)]
    rw [a]
  have h2 := congrArg (fun z : ℤ => (z : ℚ)) h
  push_cast at h2
  exact h2

lemma A0 : constantCoeff A = 1 := by
  have h := coeff_A 0
  rw [coeff_zero_eq_constantCoeff_apply] at h
  rw [h]
  simp [a]

lemma hq : (3 : ℚ⟦X⟧) * (X * A ^ 2) - 10 * (X * (X * A ^ 2)) + A - 6 * (X * A) = 1 := by
  have h3 : (3 : ℚ⟦X⟧) = C (3 : ℚ) := (map_ofNat (C (R := ℚ)) 3).symm
  have h10 : (10 : ℚ⟦X⟧) = C (10 : ℚ) := (map_ofNat (C (R := ℚ)) 10).symm
  have h6 : (6 : ℚ⟦X⟧) = C (6 : ℚ) := (map_ofNat (C (R := ℚ)) 6).symm
  rw [h3, h10, h6]
  ext m
  rcases m with _ | _ | n
  · simp [A0]
  · simp [coeff_sq, coeff_A, a] <;> norm_num
  · have := rec_q n
    simp [coeff_succ_X_mul, coeff_A, coeff_one]
    linarith

noncomputable def S : ℚ⟦X⟧ := C (6 : ℚ) * (X * A) - C (20 : ℚ) * (X * (X * A)) + 1 - C (6 : ℚ) * X

lemma S_plain : S = 6 * (X * A) - 20 * (X * (X * A)) + 1 - 6 * X := by
  simp only [S, map_ofNat]

lemma hS : S ^ 2 = 1 - 4 * X ^ 2 := by
  rw [S_plain]
  linear_combination (4 * (3 * X - 10 * X ^ 2)) * hq

lemma hode : d⁄dX ℚ S - C (4 : ℚ) * (X * (X * d⁄dX ℚ S)) + C (4 : ℚ) * (X * S) = 0 := by
  have h4 : (4 : ℚ⟦X⟧) = C (4 : ℚ) := (map_ofNat (C (R := ℚ)) 4).symm
  have hS' : S * S = 1 - C (4 : ℚ) * (X * X) := by
    calc S * S = S ^ 2 := (sq S).symm
      _ = 1 - 4 * X ^ 2 := hS
      _ = 1 - C (4 : ℚ) * (X * X) := by rw [h4]; ring
  have h := congrArg (d⁄dX ℚ) hS'
  simp only [Derivation.leibniz, smul_eq_mul, map_sub, Derivation.map_one_eq_zero,
    derivative_C, derivative_X, mul_zero, add_zero, mul_one] at h
  have h2 : (2 : ℚ⟦X⟧) * (d⁄dX ℚ S - C (4 : ℚ) * (X * (X * d⁄dX ℚ S)) + C (4 : ℚ) * (X * S)) = 0 := by
    linear_combination (-(2 * d⁄dX ℚ S)) * hS' + S * h
  have h20 : (2 : ℚ⟦X⟧) ≠ 0 := by
    intro h0
    have := congrArg (constantCoeff (R := ℚ)) h0
    rw [map_ofNat, map_zero] at this
    norm_num at this
  exact (mul_eq_zero.mp h2).resolve_left h20

lemma hs (j : ℕ) : coeff (j + 2) S = 6 * (a (j + 1) : ℚ) - 20 * a j := by
  simp [S, coeff_succ_X_mul, coeff_A, coeff_one]

lemma key (k : ℕ) :
    ((k : ℚ) + 4) * (6 * a (k + 3) - 20 * a (k + 2)) - 4 * ((k : ℚ) + 1) * (6 * a (k + 1) - 20 * a k) = 0 := by
  have h := congrArg (coeff (k + 3)) hode
  simp only [map_add, map_sub, map_zero, coeff_C_mul, coeff_succ_X_mul, coeff_derivative] at h
  have e1 : coeff (k + 3 + 1) S = 6 * (a (k + 3) : ℚ) - 20 * a (k + 2) := hs (k + 2)
  have e5 : coeff (k + 1 + 1) S = 6 * (a (k + 1) : ℚ) - 20 * a k := hs k
  have e6 : coeff (k + 2) S = 6 * (a (k + 1) : ℚ) - 20 * a k := hs k
  push_cast at h
  rw [e1, e5] at h
  linear_combination h

end OMA.S_oeis_a126931

theorem OMA.solution : type_of% @OMA.S_oeis_a126931.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have h := OMA.S_oeis_a126931.key k
  have h' : ((k : ℤ) + 4) * (6 * OMA.S_oeis_a126931.a (k + 3) - 20 * OMA.S_oeis_a126931.a (k + 2))
      - 4 * ((k : ℤ) + 1) * (6 * OMA.S_oeis_a126931.a (k + 1) - 20 * OMA.S_oeis_a126931.a k) = 0 := by
    exact_mod_cast h
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e2 : k + 3 - 2 = k + 1 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e2, e3]
  push_cast
  linarith
