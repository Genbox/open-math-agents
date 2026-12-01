import OMAStatements.S_mo_215575
import Mathlib

open OMA.S_mo_215575

theorem OMA.solution : type_of% @OMA.S_mo_215575.main := by
  intro f φ z hf hφ hconf ha hfz
  set D := fderiv ℝ f (φ z) with hD
  set L := fderiv ℝ φ z with hL
  obtain ⟨a, ha_def⟩ : ∃ a, L 1 = a := ⟨_, rfl⟩
  rw [ha_def] at ha
  have hchain : fderiv ℝ (f ∘ φ) z = D.comp L := fderiv_comp z hf hφ
  have hLw : ∀ w : ℂ, L w = w * a := by
    intro w
    have e : w = (w.re : ℝ) • (1:ℂ) + (w.im : ℝ) • Complex.I := by
      apply Complex.ext <;> simp
    have hI : L Complex.I = Complex.I * a := by
      simpa [ha_def] using hconf 1
    calc L w = L ((w.re : ℝ) • (1:ℂ) + (w.im : ℝ) • Complex.I) := congrArg L e
      _ = w * a := by
        rw [map_add, map_smul, map_smul, hI]
        apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, ha_def] <;> ring
  have hDw : ∀ w : ℂ, D w = (w.re : ℂ) * D 1 + (w.im : ℂ) * D Complex.I := by
    intro w
    have e : w = (w.re : ℝ) • (1:ℂ) + (w.im : ℝ) • Complex.I := by
      apply Complex.ext <;> simp
    calc D w = D ((w.re : ℝ) • (1:ℂ) + (w.im : ℝ) • Complex.I) := congrArg D e
      _ = _ := by
        rw [map_add, map_smul, map_smul]
        simp [Complex.real_smul]
  have h1 : fderiv ℝ (f ∘ φ) z 1 = D a := by rw [hchain]; show D (L 1) = _; rw [ha_def]
  have h2 : fderiv ℝ (f ∘ φ) z Complex.I = D (Complex.I * a) := by
    rw [hchain]; show D (L Complex.I) = _
    rw [hLw]
  have hz : fz (f ∘ φ) z = fz f (φ z) * a := by
    unfold fz
    rw [h1, h2, hDw a, hDw (Complex.I * a)]
    have hax : a = (a.re : ℂ) + (a.im : ℂ) * Complex.I := (Complex.re_add_im a).symm
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_zero, Complex.ofReal_one]
    conv_rhs => rw [hax]
    ring_nf
    simp [Complex.I_sq]
    ring
  have hbz : fbarz (f ∘ φ) z = fbarz f (φ z) * star a := by
    unfold fbarz
    rw [h1, h2, hDw a, hDw (Complex.I * a)]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_zero, Complex.ofReal_one]
    have hs : star a = (a.re : ℂ) - (a.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [hs]
    ring_nf
    simp [Complex.I_sq]
    ring
  unfold beltrami
  rw [hz, hbz, ha_def]
  have : a ≠ 0 := ha
  field_simp
