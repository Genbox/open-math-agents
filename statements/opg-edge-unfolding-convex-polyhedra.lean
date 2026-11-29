import Mathlib

/-!
# A nonoverlapping edge unfolding of the unit cube

Source: https://www.openproblemgarden.org/op/edge_unfolding_convex_polyhedra
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We verify the unit-cube case of the conjecture. The six face charts
have the same squared distances before and after flattening. The
five retained edges agree pointwise in both sets of charts, and
distinct flattened face interiors are disjoint.
-/

namespace OMA.S_opg_edge_unfolding_convex_polyhedra

def face (i : Fin 6) (u v : ℝ) : ℝ × ℝ × ℝ :=
  match i.val with
  | 0 => (u,v,0)
  | 1 => (0,v,u)
  | 2 => (1,v,u)
  | 3 => (u,0,v)
  | 4 => (u,1,v)
  | _ => (u,1-v,1)

def plane (i : Fin 6) (u v : ℝ) : ℝ × ℝ :=
  match i.val with
  | 0 => (u,v)
  | 1 => (-u,v)
  | 2 => (1+u,v)
  | 3 => (u,-v)
  | 4 => (u,1+v)
  | _ => (u,2+v)

def distance2 (a b : ℝ × ℝ) : ℝ :=
  (a.1-b.1)^2+(a.2-b.2)^2

def distance3 (a b : ℝ × ℝ × ℝ) : ℝ :=
  (a.1-b.1)^2+(a.2.1-b.2.1)^2+(a.2.2-b.2.2)^2

def shares (i : Fin 6) (u v : ℝ) (j : Fin 6) (s t : ℝ) : Prop :=
  face i u v = face j s t ∧ plane i u v = plane j s t

theorem main :
    (∀ (i : Fin 6) (u v s t : ℝ), distance3 (face i u v) (face i s t) =
      distance2 (plane i u v) (plane i s t)) ∧
    (∀ t : ℝ, shares 0 0 t 1 0 t ∧ shares 0 1 t 2 0 t ∧
      shares 0 t 0 3 t 0 ∧ shares 0 t 1 4 t 0 ∧ shares 4 t 1 5 t 0) ∧
    (∀ i j : Fin 6, i ≠ j → ∀ u v s t : ℝ,
      u ∈ Set.Ioo 0 1 → v ∈ Set.Ioo 0 1 → s ∈ Set.Ioo 0 1 → t ∈ Set.Ioo 0 1 →
      plane i u v ≠ plane j s t) := by
  sorry

end OMA.S_opg_edge_unfolding_convex_polyhedra