import OMAStatements.S_mo_115803
import Mathlib

theorem expD1 (m k : ℝ) : deriv (fun s : ℝ => Real.exp (m * s + k)) = fun s => m * Real.exp (m * s + k) := by
  funext s
  have h : HasDerivAt (fun s : ℝ => Real.exp (m * s + k)) (Real.exp (m * s + k) * (m * 1)) s :=
    ((hasDerivAt_id s).const_mul m |>.add_const k).exp
  rw [h.deriv]; ring

theorem expD2 (m k x : ℝ) :
    deriv (deriv (fun s : ℝ => Real.exp (m * s + k))) x = m ^ 2 * Real.exp (m * x + k) := by
  rw [expD1]
  have h : HasDerivAt (fun s : ℝ => m * Real.exp (m * s + k)) (m * (Real.exp (m * x + k) * (m * 1))) x :=
    (((hasDerivAt_id x).const_mul m |>.add_const k).exp).const_mul m
  rw [h.deriv]; ring

theorem OMA.solution : type_of% @OMA.S_mo_115803.main := by
  intro a b c u
  have key : ∀ x y t : ℝ,
      deriv (fun s => u x y s) t - (deriv (deriv (fun s => u s y t)) x - deriv (deriv (fun s => u x s t)) y)
        = (c - (a ^ 2 - b ^ 2)) * Real.exp (a * x + b * y + c * t) := by
    intro x y t
    have e1 : (fun s => u s y t) = fun s => Real.exp (a * s + (b * y + c * t)) := by
      funext s; simp only [u]; rw [add_assoc]
    have e2 : (fun s => u x s t) = fun s => Real.exp (b * s + (a * x + c * t)) := by
      funext s; simp only [u]; congr 1; ring
    have e3 : (fun s => u x y s) = fun s => Real.exp (c * s + (a * x + b * y)) := by
      funext s; simp only [u]; congr 1; ring
    rw [e1, e2, e3, expD2, expD2, expD1]
    have : Real.exp (a * x + (b * y + c * t)) = Real.exp (a * x + b * y + c * t) := by congr 1; ring
    have : Real.exp (b * y + (a * x + c * t)) = Real.exp (a * x + b * y + c * t) := by congr 1; ring
    have : Real.exp (c * t + (a * x + b * y)) = Real.exp (a * x + b * y + c * t) := by congr 1; ring
    simp only [*]; ring
  constructor
  · intro h
    have := key 0 0 0
    rw [sub_eq_zero.mpr (h 0 0 0 |>.trans (by rfl)) |> fun h' => h'] at this
    simp at this
    linarith
  · intro h x y t
    have := key x y t
    rw [h, sub_self, zero_mul] at this
    linarith
