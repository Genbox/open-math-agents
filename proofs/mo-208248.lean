import OMAStatements.S_mo_208248
import Mathlib

open Complex in
theorem circ_dist (R : ℝ) (hR : 0 < R) (s t : ℝ) :
    dist ((R : ℂ) * exp (I * ((s / R : ℝ) : ℂ))) ((R : ℂ) * exp (I * ((t / R : ℝ) : ℂ))) =
      R * ‖Complex.exp (I * (((s - t) / R : ℝ) : ℂ)) - 1‖ := by
  rw [dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
  congr 1
  have h : Complex.exp (I * ((s / R : ℝ) : ℂ)) - Complex.exp (I * ((t / R : ℝ) : ℂ)) =
      Complex.exp (I * ((t / R : ℝ) : ℂ)) * (Complex.exp (I * (((s - t) / R : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
theorem sinlow (K δ : ℝ) (hK : 1 < K) (hδ1 : δ ≤ 1) (hδ2 : δ ≤ 6 * (1 - 1 / K)) (z : ℝ)
    (hz : |z| ≤ δ) : |z| / K ≤ |Real.sin z| := by
  have hK0 : 0 < K := by linarith
  have key : ∀ w : ℝ, 0 ≤ w → w ≤ δ → w / K ≤ Real.sin w := by
    intro w hw0 hwδ
    rcases hw0.eq_or_lt with h | h
    · subst h; simp
    · have h1 := Real.sin_gt_sub_cube h
      have h2 : w ^ 2 ≤ 6 * (1 - 1 / K) := by nlinarith
      have h3 : w / K = w - w * (1 - 1 / K) := by field_simp; ring
      nlinarith [mul_le_mul_of_nonneg_left h2 h.le]
  have hpos : ∀ w : ℝ, 0 ≤ w → w ≤ δ → 0 ≤ Real.sin w := by
    intro w hw0 hwδ
    exact Real.sin_nonneg_of_nonneg_of_le_pi hw0 (by linarith [Real.pi_gt_three])
  rcases le_total 0 z with h | h
  · rw [abs_of_nonneg h] at hz ⊢
    rw [abs_of_nonneg (hpos z h hz)]; exact key z h hz
  · rw [abs_of_nonpos h] at hz ⊢
    rw [← abs_neg, ← Real.sin_neg, abs_of_nonneg (hpos _ (by linarith) hz)]
    exact key _ (by linarith) hz

theorem OMA.solution : type_of% @OMA.S_mo_208248.main := by
  intro L K hL hK
  have hK0 : 0 < K := by linarith
  set δ : ℝ := min 1 (6 * (1 - 1 / K)) with hδ
  have hKi : 1 / K < 1 := by rw [div_lt_one hK0]; exact hK
  have hδpos : 0 < δ := lt_min one_pos (by linarith)
  set R : ℝ := L / (2 * δ) with hRdef
  have hR : 0 < R := by positivity
  refine ⟨fun t => (R : ℂ) * Complex.exp (Complex.I * ((t / R : ℝ) : ℂ)), ?_, ?_, ?_⟩
  · fun_prop
  · intro s t hst
    rw [circ_dist R hR]
    have hn : ‖Complex.exp (Complex.I * (((s - t) / R : ℝ) : ℂ)) - 1‖ = |2 * Real.sin ((s - t) / R / 2)| := by
      rw [Complex.norm_exp_I_mul_ofReal_sub_one]; rfl
    have hd : dist s t = |s - t| := Real.dist_eq s t
    rw [hd] at hst ⊢
    constructor
    · rw [hn, abs_mul, abs_two]
      have hyδ : |(s - t) / R / 2| ≤ δ := by
        rw [abs_div, abs_div, abs_of_pos hR, abs_two, div_div, div_le_iff₀ (by positivity)]
        have : R * 2 * δ = L := by rw [hRdef]; field_simp
        linarith
      have := sinlow K δ hK (min_le_left _ _) (min_le_right _ _) _ hyδ
      have e : |(s - t) / R / 2| = |s - t| / (R * 2) := by
        rw [abs_div, abs_div, abs_of_pos hR, abs_two, div_div]
      rw [e] at this
      have h4 : |s - t| / K = R * 2 * (|s - t| / (R * 2) / K) := by field_simp
      rw [h4]
      nlinarith [hR]
    · have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := (s - t) / R)
      have h5 : R * ‖Complex.exp (Complex.I * (((s - t) / R : ℝ) : ℂ)) - 1‖ ≤ R * |(s - t) / R| :=
        mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using this) hR.le
      rw [abs_div, abs_of_pos hR, mul_div_cancel₀ _ hR.ne'] at h5
      nlinarith [abs_nonneg (s - t)]
  · rintro ⟨K', A, hK', hA, h⟩
    have hb : ∀ s t : ℝ, dist ((R : ℂ) * Complex.exp (Complex.I * ((s / R : ℝ) : ℂ))) ((R : ℂ) * Complex.exp (Complex.I * ((t / R : ℝ) : ℂ))) ≤ 2 * R := by
      intro s t
      rw [circ_dist R hR, mul_comm 2 R]
      refine mul_le_mul_of_nonneg_left ?_ hR.le
      calc _ ≤ ‖Complex.exp (Complex.I * (((s - t) / R : ℝ) : ℂ))‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [Complex.norm_exp_I_mul_ofReal]; norm_num
    have h1 := (h 0 (K' * (2 * R + A + 1))).1
    have h2 := hb 0 (K' * (2 * R + A + 1))
    have hK0' : 0 < K' := by linarith
    have hd : dist (0:ℝ) (K' * (2 * R + A + 1)) = K' * (2 * R + A + 1) := by
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    rw [hd, mul_div_cancel_left₀ _ hK0'.ne'] at h1
    simp only at h1 h2
    linarith
