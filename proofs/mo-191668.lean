import OMAStatements.S_mo_191668
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_191668.main := by
  intro G _ _ hl hr ⟨x, y, hxy⟩
  constructor
  · apply Isometry.of_dist_eq
    intro a b
    have h1 := hl a (a⁻¹) (b⁻¹)
    have h2 := hr (a * a⁻¹) (a * b⁻¹) b
    simp at h1 h2
    rw [← h1, ← h2, dist_comm]
  · rintro ⟨a, b, h⟩
    have hb : b = a⁻¹ := by
      have := h 1
      simp at this
      exact eq_inv_of_mul_eq_one_right this.symm
    subst hb
    apply hxy
    have e1 := h (x * y)
    have e2 := h x
    have e3 := h y
    have e4 : (x * y)⁻¹ = x⁻¹ * y⁻¹ := by
      rw [e1, e2, e3]; simp only [mul_assoc, inv_mul_cancel_left]
    rw [mul_inv_rev] at e4
    have e5 := congrArg Inv.inv e4
    simpa using e5
