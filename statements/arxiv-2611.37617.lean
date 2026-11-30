import Mathlib

/-!
# Sublinearity of a finite support function

Source: https://arxiv.org/abs/2611.37617, Lemma 2.1(a).
Authors: L. R. Lucambio Pérez and L. F. Prudente.

The maximum of a nonempty finite family of real linear functionals is
positively homogeneous and subadditive. This is the finite-index case
of the directional support function.
-/

namespace OMA.S_arxiv_2611_37617

noncomputable def support {ι V : Type} [AddCommGroup V] [Module ℝ V]
    (s : Finset ι) (hs : s.Nonempty) (F : ι → V →ₗ[ℝ] ℝ) (v : V) : ℝ :=
  s.sup' hs (fun i => F i v)

theorem main : ∀ {ι V : Type} [AddCommGroup V] [Module ℝ V]
    (s : Finset ι) (hs : s.Nonempty) (F : ι → V →ₗ[ℝ] ℝ)
    (x y : V) (t : ℝ), 0 ≤ t →
    support s hs F (t • x) = t * support s hs F x ∧
    support s hs F (x + y) ≤ support s hs F x + support s hs F y := by
  sorry

end OMA.S_arxiv_2611_37617