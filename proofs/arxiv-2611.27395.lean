import OMAStatements.S_arxiv_2611_27395
import Mathlib

open OMA.S_arxiv_2611_27395

private lemma recurrence (x : ℕ → ℂ) (n : ℕ) :
    delannoy x (n + 2) = (1 + x (n + 2)) * delannoy x (n + 1) +
      x (if (n + 2) % 2 = 1 then n + 2 else n + 1) * delannoy x n := by
  simp only [delannoy, paths, List.map_append, List.sum_append, List.map_map,
    Function.comp_def, weight, List.sum_map_mul_left, add_mul, one_mul]

private lemma nonzero_of_im_ne {z : ℂ} (h : z.im ≠ 0) : z ≠ 0 := by
  intro e
  exact h (by simp [e])

private lemma inverse_im_negative {z : ℂ} (h : 0 < z.im) : z⁻¹.im < 0 := by
  rw [Complex.inv_im]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos h) (Complex.normSq_pos.mpr (nonzero_of_im_ne h.ne'))

private lemma inverse_im_positive {z : ℂ} (h : z.im < 0) : 0 < z⁻¹.im := by
  rw [Complex.inv_im]
  exact div_pos (neg_pos.mpr h) (Complex.normSq_pos.mpr (nonzero_of_im_ne h.ne))

private lemma pair_update {u v a b : ℂ}
    (hu : 0 < u.im) (hv : 0 < v.im) (ha : a ≠ 0)
    (hratio : 0 < (a / b).im) :
    (1 + u) * a + u * b ≠ 0 ∧
    0 < (((1 + v) * ((1 + u) * a + u * b) + u * a) / ((1 + u) * a + u * b)).im := by
  let Q := (1 : ℂ) + u⁻¹ + (a / b)⁻¹
  have hQ : Q.im < 0 := by
    have h₁ := inverse_im_negative hu
    have h₂ := inverse_im_negative hratio
    simp only [Q, Complex.add_im, Complex.one_im, zero_add]
    linarith
  have hQ0 := nonzero_of_im_ne hQ.ne
  have hu0 := nonzero_of_im_ne hu.ne'
  have hfactor : (1 + u) * a + u * b = u * a * Q := by
    dsimp [Q]
    field_simp [ha, hu0]
    ring
  have hn : (1 + u) * a + u * b ≠ 0 := by
    rw [hfactor]
    exact mul_ne_zero (mul_ne_zero hu0 ha) hQ0
  refine ⟨hn, ?_⟩
  have heq :
      ((1 + v) * ((1 + u) * a + u * b) + u * a) / ((1 + u) * a + u * b) =
        1 + v + Q⁻¹ := by
    rw [hfactor]
    field_simp [ha, hu0, hQ0]
  rw [heq, Complex.add_im, Complex.add_im, Complex.one_im, zero_add]
  exact add_pos hv (inverse_im_positive hQ)

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_27395.main := by
  intro x n hx
  let D := delannoy x
  have hzero : D 0 = 1 := by simp [D, delannoy, paths, weight]
  have hone : D 1 = 1 + x 1 := by simp [D, delannoy, paths, weight]
  have first : D 1 ≠ 0 := by
    apply nonzero_of_im_ne
    rw [hone, Complex.add_im, Complex.one_im, zero_add]
    exact (hx 1 (by omega)).ne'
  have even_rule (m : ℕ) :
      D (2 * m + 2) = (1 + x (2 * m + 2)) * D (2 * m + 1) + x (2 * m + 1) * D (2 * m) := by
    simpa [D, show (2 * m + 2) % 2 ≠ 1 by omega] using recurrence x (2 * m)
  have odd_rule (m : ℕ) :
      D (2 * m + 3) = (1 + x (2 * m + 3)) * D (2 * m + 2) + x (2 * m + 3) * D (2 * m + 1) := by
    simpa [D, show (2 * m + 1 + 2) % 2 = 1 by omega, ← Nat.add_assoc] using recurrence x (2 * m + 1)
  have base : 0 < (D 2 / D 1).im := by
    have hd : 0 < (1 + x 1).im := by simpa using hx 1 (by omega)
    have hd0 : 1 + x 1 ≠ 0 := nonzero_of_im_ne hd.ne'
    have heq : D 2 / D 1 = 1 + x 2 + (1 - (1 + x 1)⁻¹) := by
      rw [show D 2 = (1 + x 2) * D 1 + x 1 * D 0 from even_rule 0, hzero, hone]
      field_simp [hd0]
      <;> ring
    rw [heq]
    have hn := inverse_im_negative hd
    have hx2 := hx 2 (by omega)
    simp only [Complex.add_im, Complex.sub_im, Complex.one_im, zero_add, zero_sub]
    linarith
  have pair (m : ℕ) : D (2 * m + 1) ≠ 0 ∧ 0 < (D (2 * m + 2) / D (2 * m + 1)).im := by
    induction m with
    | zero => exact ⟨first, base⟩
    | succ m ih =>
      obtain ⟨_, hratio⟩ := ih
      have ha : D (2 * m + 2) ≠ 0 := by
        intro h
        simp [h] at hratio
      have hp := pair_update (hx (2 * m + 3) (by omega)) (hx (2 * (m + 1) + 2) (by omega))
        ha hratio
      have hEvenNext : D (2 * (m + 1) + 2) =
          (1 + x (2 * (m + 1) + 2)) * D (2 * m + 3) + x (2 * m + 3) * D (2 * m + 2) := by
        simpa only [show 2 * (m + 1) + 1 = 2 * m + 3 by omega,
          show 2 * (m + 1) = 2 * m + 2 by omega] using even_rule (m + 1)
      change D (2 * m + 3) ≠ 0 ∧ 0 < (D (2 * (m + 1) + 2) / D (2 * m + 3)).im
      rw [hEvenNext, odd_rule]
      exact hp
  change D n ≠ 0
  by_cases h : n = 0
  · simp [h, hzero]
  by_cases hpar : n % 2 = 0
  · obtain ⟨m, hm⟩ : ∃ m, n = 2 * m + 2 := ⟨n / 2 - 1, by omega⟩
    rw [hm]
    intro he
    have hn := (pair m).2
    simp [he] at hn
  · obtain ⟨m, hm⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    rw [hm]
    exact (pair m).1