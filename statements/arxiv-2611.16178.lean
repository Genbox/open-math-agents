import Mathlib

/-!
# Intersection of a line and a sphere

Source: https://arxiv.org/abs/2611.16178, Lemma 3.6.
Authors: Masatake Hirao, Koji Imamura, Hiroshi Nozaki, Masanori Sawa,
and Tomoki Tamaru.

A sphere and a line through two distinct points of the sphere have no
other points in common. This holds in arbitrary real inner product spaces
and their affine torsors.
-/

namespace OMA.S_arxiv_2611_16178

open EuclideanGeometry

theorem main : ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (s : Sphere P) (p q r : P)
    (hp : p ∈ s) (hq : q ∈ s) (hr : r ∈ s) (hpq : p ≠ q)
    (hline : r ∈ affineSpan ℝ ({p, q} : Set P)),
    r = p ∨ r = q := by
  sorry

end OMA.S_arxiv_2611_16178