import Mathlib

/-!
# Monotonicity of multi-shot recovery

Source: https://arxiv.org/abs/2611.30470, Proposition 2.10
Authors: Nicolas Boullé, Diana Halikias, Samuel E. Otto, Alex Townsend.

Stacking additional input-solution pairs cannot decrease the rank of the recovery map,
and cannot destroy injectivity. The maps for individual pairs are modeled as arbitrary
linear maps; this includes the paper's parameter-to-output maps. Rank is cardinal-valued.
-/

namespace OMA.S_arxiv_2611_30470

def stack {n m : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]
    (d : Fin m → (Fin n → ℝ) →ₗ[ℝ] V) : (Fin n → ℝ) →ₗ[ℝ] (Fin m → V) :=
  LinearMap.pi d

theorem main : ∀ (n m M : ℕ) (h : m ≤ M) (V : Type) [AddCommGroup V] [Module ℝ V]
    (d : Fin M → (Fin n → ℝ) →ₗ[ℝ] V),
    let small := stack (fun i : Fin m => d (Fin.castLE h i))
    let large := stack d
    large.ker ≤ small.ker ∧ small.rank ≤ large.rank ∧
      (Function.Injective small → Function.Injective large) := by
  sorry

end OMA.S_arxiv_2611_30470