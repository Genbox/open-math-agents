import OMAStatements.S_mo_225402
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_225402.main := by
  intro n _ a b s k
  have key : ∀ (c : ZMod n) (B : ZMod n → ℂ),
      ∑ x, ZMod.stdAddChar (-(x * k)) * B (x + c) =
        ZMod.stdAddChar (c * k) * ∑ z, ZMod.stdAddChar (-(z * k)) * B z := by
    intro c B
    rw [Finset.mul_sum]
    rw [← Equiv.sum_comp (Equiv.addRight c) (fun z => ZMod.stdAddChar (c * k) * (ZMod.stdAddChar (-(z * k)) * B z))]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Equiv.coe_addRight]
    rw [← mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp only [ZMod.dft_apply, smul_eq_mul, OMA.S_mo_225402.correlation]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have e1 : ∑ x, ZMod.stdAddChar (-(x * k)) * (a t y * b (Bool.xor s t) (x + OMA.S_mo_225402.signedIndex s y))
      = a t y * ∑ x, ZMod.stdAddChar (-(x * k)) * b (Bool.xor s t) (x + OMA.S_mo_225402.signedIndex s y) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  rw [e1, key, ← Finset.mul_sum]
  have e2 : ZMod.stdAddChar (OMA.S_mo_225402.signedIndex s y * k) = ZMod.stdAddChar (-(y * -OMA.S_mo_225402.signedIndex s k)) := by
    congr 1
    cases s <;> simp [OMA.S_mo_225402.signedIndex]
  rw [e2]
  simp only [← Finset.mul_sum, mul_assoc]
  ring
