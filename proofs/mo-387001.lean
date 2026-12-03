import OMAStatements.S_mo_387001
import Mathlib

open OMA.S_mo_387001 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_387001.main := by
  intro X Y Z
  have h (a b c : V) : (columns a b c).det = -(columns b a c).det := by
    simp [columns, Matrix.det_fin_three]
    ring
  constructor
  · unfold F
    calc
      (∫ p : V, (columns (X p) (Y p) (Z p)).det) =
          ∫ p : V, -(columns (Y p) (X p) (Z p)).det := by
            congr 1; funext p; exact h _ _ _
      _ = _ := integral_neg _
  · unfold F
    have hz (p : V) : (columns (X p) (X p) (Z p)).det = 0 := by
      have hh := h (X p) (X p) (Z p)
      linarith
    simp [hz]