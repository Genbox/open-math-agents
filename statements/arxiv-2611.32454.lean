import Mathlib

/-!
# Even and odd derivations of the third filiform algebra of dimension (2, 2)

Source: https://arxiv.org/abs/2611.32454, Theorem 1 for the third case of
the family F₁,₂, also computed in Example 1 and Appendix A.1.
Authors: Kh. A. Muratova and M. D. Tyan.

The basis is ordered as e₁, e₂, y₁, y₂, and row i of a matrix gives
the image of basis vector i. The signed Leibniz identity is written
in basis coordinates using Equation (6).
-/

namespace OMA.S_arxiv_2611_32454

def parity (i : Fin 4) : ℕ := if i.val < 2 then 0 else 1

def constants (i j k : Fin 4) : ℂ :=
  if i.val = 0 ∧ j.val = 2 ∧ k.val = 3 then 1
  else if i.val = 2 ∧ j.val = 0 ∧ k.val = 3 then -1
  else if i.val = 2 ∧ j.val = 2 ∧ k.val = 1 then 1
  else 0

def IsDerivation (ε : ℕ) (D : Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  (∀ i j, (parity i + ε) % 2 ≠ parity j → D i j = 0) ∧
  ∀ i j k,
    (∑ l, constants i j l * D l k) =
      (∑ l, D i l * constants l j k) +
      (-1 : ℂ) ^ (ε * parity i) * (∑ l, D j l * constants i l k)

def entry {α : Type} (a b c d : α) (i : Fin 4) : α :=
  if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d

def evenMatrix (a₁ a₂ c₁ c₂ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ := fun i j =>
  entry (entry a₁ a₂ 0 0 j) (entry 0 (2 * c₁) 0 0 j)
    (entry 0 0 c₁ c₂ j) (entry 0 0 0 (a₁ + c₁) j) i

def oddMatrix (u₁ u₂ w₁ w₂ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ := fun i j =>
  entry (entry 0 0 u₁ u₂ j) (entry 0 0 0 (2 * w₁) j)
    (entry w₁ w₂ 0 0 j) (entry 0 u₁ 0 0 j) i

theorem main : ∀ D : Matrix (Fin 4) (Fin 4) ℂ,
    (IsDerivation 0 D ↔ ∃ a₁ a₂ c₁ c₂, D = evenMatrix a₁ a₂ c₁ c₂) ∧
    (IsDerivation 1 D ↔ ∃ u₁ u₂ w₁ w₂, D = oddMatrix u₁ u₂ w₁ w₂) := by
  sorry

end OMA.S_arxiv_2611_32454