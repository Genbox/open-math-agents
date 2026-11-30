import Mathlib

/-!
# The collapse point of cyclic snap on polygons

Source: https://arxiv.org/abs/2611.37654, Theorem 1.2.
Title: The dynamics of cyclic snap on polygons (Polymath Jr. 2026).

An `N`-gon is an `N`-tuple of points of the plane, with indices read modulo `N`. The snap
operation `snap i` moves the `i`-th vertex to the midpoint of its two neighbours, and the cyclic
snap `T = s_{N-1} ∘ ... ∘ s_0` applies `snap 0, snap 1, ..., snap (N-1)` in this order. The theorem
says that all vertices of `T^k v` converge to the single point
`(2 v_{N-1} + v_1 + ... + v_{N-2}) / N`.

Formalization notes: polygons are `Fin N → ℝ × ℝ` with `N = n + 2 ≥ 2`. The paper states the
theorem for `N ≥ 1`; for `N = 1` the displayed weights do not give the right limit (the polygon is
fixed, with limit `v_0`), so the case `N = 1` is not covered. The statement says that for every
vertex index `i` the sequence `(T^k v)_i` converges to the weighted average.
-/

namespace OMA.S_arxiv_2611_37654

/-- Snap at vertex `i`: replace `v i` by the midpoint of `v (i-1)` and `v (i+1)` (indices mod `N`). -/
noncomputable def snap {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ} [NeZero N] (i : Fin N)
    (v : Fin N → E) : Fin N → E :=
  Function.update v i ((1 / 2 : ℝ) • (v (i - 1) + v (i + 1)))

/-- Cyclic snap `T = s_{N-1} ∘ ... ∘ s_0`: apply `snap 0`, then `snap 1`, ..., then `snap (N-1)`. -/
noncomputable def cyclicSnap {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ} [NeZero N]
    (v : Fin N → E) : Fin N → E :=
  (List.finRange N).foldl (fun w i => snap i w) v

theorem main : ∀ (n : ℕ) (v : Fin (n + 2) → ℝ × ℝ) (i : Fin (n + 2)),
    Filter.Tendsto (fun k : ℕ => (cyclicSnap^[k] v) i) Filter.atTop
      (nhds (((2 : ℝ) / (n + 2)) • v (Fin.last (n + 1)) +
        ((1 : ℝ) / (n + 2)) •
          ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) => 1 ≤ j.val ∧ j.val ≤ n), v j)) := by
  sorry

end OMA.S_arxiv_2611_37654
