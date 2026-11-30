import Mathlib

/-!
# A common sphere from right angles

Source: https://arxiv.org/abs/2611.14277, Theorem 3.5.
Author: Jan Pavlík.

A set whose non-pole points form right angles with two fixed poles lies on
the sphere with those poles as a diameter. This formalizes the geometric
consequence of vertex-wise orthogonality; it does not derive orthogonality
from the definition of an orthogonally bipolar polytope.
-/

namespace OMA.S_arxiv_2611_14277

open EuclideanGeometry

theorem main : ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (p q : P) (S : Set P)
    (h : ∀ x ∈ S, x ≠ p → x ≠ q → ∠ p x q = Real.pi / 2),
    S ⊆ (Sphere.ofDiameter p q : Set P) := by
  sorry

end OMA.S_arxiv_2611_14277