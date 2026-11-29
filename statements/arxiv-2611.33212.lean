import Mathlib

/-!
# Uniform affine permutations at constraint ports

Source: https://arxiv.org/abs/2611.33212, Lemma 2.6.
Authors: Siddharth Bhandari and Abhishek Khetan.

At every port, an independently uniform invertible affine map is applied
to the symbol read there. For a fixed word, the joint law of the output
symbols is uniform on the full product. Thus the acceptance probability is
the r-th power of the local density, and the expected accepted count is
9^m times that probability. Probabilities are finite uniform averages.
-/

namespace OMA.S_arxiv_2611_33212

open scoped BigOperators

abbrev PortMaps (K : Type) [Field K] (r ℓ : ℕ) :=
  Fin r → Fin ℓ → Kˣ × K

def views {K : Type} [Field K] {m r ℓ : ℕ}
    (Γ : Fin r → Fin ℓ → Fin m) (x : Fin m → K)
    (θ : PortMaps K r ℓ) : Fin r → Fin ℓ → K :=
  fun a t => (θ a t).1.val * x (Γ a t) + (θ a t).2

noncomputable def countWhere {A : Type} [Fintype A] (P : A → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter P).card

theorem main :
    ∀ {K : Type} [Field K] [Fintype K] [DecidableEq K],
    Fintype.card K = 9 →
    ∀ (m r ℓ : ℕ) (Γ : Fin r → Fin ℓ → Fin m) (Q : Finset (Fin ℓ → K)),
    let N := (Fintype.card (PortMaps K r ℓ) : ℚ)
    let accepts := fun θ x => ∀ a, views Γ x θ a ∈ Q
    (∀ (x : Fin m → K) (y : Fin r → Fin ℓ → K),
      (countWhere (fun θ => views Γ x θ = y) : ℚ) / N = 1 / (9 : ℚ) ^ (r * ℓ)) ∧
    (∀ x : Fin m → K,
      (countWhere (fun θ => accepts θ x) : ℚ) / N =
        ((Q.card : ℚ) / 9 ^ ℓ) ^ r) ∧
    (∑ θ : PortMaps K r ℓ, (countWhere (accepts θ) : ℚ)) / N =
      9 ^ m * ((Q.card : ℚ) / 9 ^ ℓ) ^ r := by
  sorry

end OMA.S_arxiv_2611_33212