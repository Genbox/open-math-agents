import OMAStatements.S_mo_219089
import Mathlib

open OMA.S_mo_219089

theorem OMA.solution : type_of% @OMA.S_mo_219089.main := by
  intro n k _ _ p
  have f1 : ∀ q : {q : Equiv.Perm (ZMod n) // shiftProduct k q = p},
      (q.val * indexShift n k) ^ 2 = p * indexShift n k := by
    intro q
    have h' : q.val * indexShift n k * q.val = p := q.property
    calc (q.val * indexShift n k) ^ 2 = q.val * indexShift n k * q.val * indexShift n k := by rw [pow_two]; simp only [mul_assoc]
      _ = p * indexShift n k := by rw [h']
  have f2 : ∀ r : {r : Equiv.Perm (ZMod n) // r ^ 2 = p * indexShift n k},
      shiftProduct k (r.val * (indexShift n k)⁻¹) = p := by
    intro r
    have h := r.property
    have h3 : r.val * r.val = p * indexShift n k := by rw [← pow_two]; exact h
    have h2 : r.val * r.val * (indexShift n k)⁻¹ = p := by rw [h3]; group
    show r.val * (indexShift n k)⁻¹ * indexShift n k * (r.val * (indexShift n k)⁻¹) = p
    calc r.val * (indexShift n k)⁻¹ * indexShift n k * (r.val * (indexShift n k)⁻¹)
        = r.val * r.val * (indexShift n k)⁻¹ := by group
      _ = p := h2
  refine ⟨{ toFun := fun q => ⟨q.val * indexShift n k, f1 q⟩
            invFun := fun r => ⟨r.val * (indexShift n k)⁻¹, f2 r⟩
            left_inv := fun q => Subtype.ext (by simp)
            right_inv := fun r => Subtype.ext (by simp) }, ?_, ?_⟩
  · intro q; rfl
  · intro r; rfl
