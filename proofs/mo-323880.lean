import OMAStatements.S_mo_323880
import Mathlib

open OMA.S_mo_323880

theorem OMA.solution : type_of% @OMA.S_mo_323880.main := by
  intro u p q f rho E hb hp hq he
  have hb0 : (fun t => u t 0) = fun _ => 0 := funext (fun t => (hb t).1)
  have hb1 : (fun t => u t 1) = fun _ => 0 := funext (fun t => (hb t).2)
  have hs : u 0 = p := funext hp
  have hq0 := hq 0
  have hq1 := hq 1
  rw [hb0] at hq0
  rw [hb1] at hq1
  simp only [deriv_const] at hq0 hq1
  have he0 := he 0
  have he1 := he 1
  rw [hb0, hs] at he0
  rw [hb1, hs] at he1
  have hz : deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by
    funext t
    simp
  rw [hz] at he0 he1
  simp only [deriv_const, mul_zero, zero_sub, neg_mul] at he0 he1
  refine ⟨hq0.symm, hq1.symm, ?_, ?_⟩
  · simpa only [neg_mul] using he0.symm
  · simpa only [neg_mul] using he1.symm