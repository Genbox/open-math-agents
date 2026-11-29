import Mathlib

/-!
# Hausdorff dimension and matched-base volumes of a layered lift

Source: https://arxiv.org/abs/2611.21833, Proposition 6.3, T. Borges, B. Foster,
A. Iosevich, Y. Ou, and E. Palsson.

The lift at zero and the standard basis vectors preserves Hausdorff dimension.
The volumes with a matched base are the pinned distances divided by the
factorial of the simplex dimension. Volumes use the Gram determinant of
the edge vectors.
-/

noncomputable section

open scoped InnerProductSpace

namespace OMA.S_arxiv_2611_21833

abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev Ambient (n m : ℕ) := WithLp 2 (Point n × Point m)

def level {m : ℕ} : Option (Fin m) → Point m
  | none => 0
  | some j => EuclideanSpace.single j 1

def atLevel {n m : ℕ} (e : Point m) (x : Point n) : Ambient n m :=
  WithLp.toLp 2 (x, e)

def layers {n m : ℕ} (E : Set (Point n)) : Set (Ambient n m) :=
  ⋃ j : Option (Fin m), atLevel (level j) '' E

def matchedEdges {n m : ℕ} (x : Point n) (z : Ambient n m) :
    Fin m ⊕ Unit → Ambient n m
  | Sum.inl j => atLevel (EuclideanSpace.single j 1) 0
  | Sum.inr _ => z - atLevel 0 x

noncomputable def matchedVolume {n m : ℕ} (x : Point n) (z : Ambient n m) : ℝ :=
  Real.sqrt (Matrix.det
    (fun i j => ⟪matchedEdges x z i, matchedEdges x z j⟫_ℝ :
      Matrix (Fin m ⊕ Unit) (Fin m ⊕ Unit) ℝ)) / ((m + 1).factorial : ℝ)

theorem main :
    ∀ (n m : ℕ), 1 ≤ n → 1 ≤ m → ∀ E : Set (Point n),
      dimH (layers (m := m) E) = dimH E ∧
      ∀ x ∈ E,
        matchedVolume (m := m) x '' layers E =
          (fun y => dist y x / ((m + 1).factorial : ℝ)) '' E := by
  sorry

end OMA.S_arxiv_2611_21833