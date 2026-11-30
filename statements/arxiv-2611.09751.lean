import Mathlib

/-!
# Drift-invariant affine spaces of discount curves

Source: https://arxiv.org/abs/2611.09751, Proposition 2.2 (drift-invariant affine spaces)
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Setting of the paper: a discount curve `p : ℝ₊ → ℝ` (time to maturity `x ≥ 0`) has, under a
risk-neutral measure, the drift `Φ(f) = f' - f(0) f`, where `f'` is the (one-sided at `0`) derivative.
An affine space `A = p₀ + V` of `C¹` functions is *drift-invariant* if `f(0) = 1` and `Φ(f) ∈ V` for
all `f ∈ A`. Proposition 2.2 says this holds iff
`p₀(0) = 1`, `h(0) = 0` for all `h ∈ V`, `Φ(p₀) ∈ V`, and `Ψ(V) ⊆ V` for the linear map
`Ψ(h) = h' - h(0) p₀`.

Formalization notes: functions on `ℝ₊` are `ℝ≥0 → ℝ`; `C¹` means `ContDiffOn ℝ 1` on `[0, ∞)` of the
extension `t ↦ f ⌊t⌋₊` (so the derivative at `0` is the one-sided one); `V` is an arbitrary
`ℝ`-linear subspace of `ℝ≥0 → ℝ` consisting of `C¹` functions, `p₀` is `C¹`. The proposition is
stated in full (an `iff`), with `Φ`, `Ψ` written out as functions.
-/

namespace OMA.S_arxiv_2611_09751

open Set

/-- `C¹` on `ℝ₊ = [0, ∞)` (one-sided at `0`). -/
def IsC1 (f : NNReal → ℝ) : Prop :=
  ContDiffOn ℝ 1 (fun t : ℝ => f t.toNNReal) (Ici 0)

/-- The derivative of `f` on `ℝ₊` (one-sided at `0`). -/
noncomputable def derivPos (f : NNReal → ℝ) (x : NNReal) : ℝ :=
  derivWithin (fun t : ℝ => f t.toNNReal) (Ici 0) (x : ℝ)

/-- Drift-invariance of the affine space `p₀ + V`: every `f` in it has `f(0) = 1` and drift
`Φ(f) = f' - f(0) f` in `V`. -/
def DriftInvariant (p₀ : NNReal → ℝ) (V : Submodule ℝ (NNReal → ℝ)) : Prop :=
  ∀ f : NNReal → ℝ, (∃ h ∈ V, f = p₀ + h) →
    f 0 = 1 ∧ (fun x => derivPos f x - f 0 * f x) ∈ V

/-- Proposition 2.2. -/
theorem main : ∀ (p₀ : NNReal → ℝ) (V : Submodule ℝ (NNReal → ℝ)),
    IsC1 p₀ → (∀ h ∈ V, IsC1 h) →
    (DriftInvariant p₀ V ↔
      (p₀ 0 = 1 ∧ (∀ h ∈ V, h 0 = 0) ∧
        (fun x => derivPos p₀ x - p₀ 0 * p₀ x) ∈ V ∧
        ∀ h ∈ V, (fun x => derivPos h x - h 0 * p₀ x) ∈ V)) := by
  sorry

end OMA.S_arxiv_2611_09751
