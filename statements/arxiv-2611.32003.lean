import Mathlib

/-!
# Coefficient stabilization for partial compositions

Source: https://arxiv.org/abs/2611.32003, Lemma 4.6,
by Rinkila Bhutia and Zuiner Jamir.

The partial compositions of elementary formal endomorphisms are
Cauchy for the t-adic filtration. The coefficient ring is allowed to
be any semiring, including the endomorphisms with composition as
multiplication. Cauchyness is expressed as eventual simultaneous
agreement in degrees at most each fixed bound.
-/

namespace OMA.S_arxiv_2611_32003

noncomputable def composition {R : Type} [Semiring R] (m : ℕ → ℕ) (q : ℕ → R) : ℕ → PowerSeries R
  | 0 => 1
  | i + 1 => (1 + PowerSeries.monomial (m i) (q i)) * composition m q i

def AdicCauchy {R : Type} [Semiring R] (f : ℕ → PowerSeries R) : Prop :=
  ∀ N : ℕ, ∃ I : ℕ, ∀ i j : ℕ, I ≤ i → I ≤ j →
    ∀ k ≤ N, PowerSeries.coeff k (f i) = PowerSeries.coeff k (f j)

theorem main :
    ∀ (R : Type) [Semiring R] (m : ℕ → ℕ) (q : ℕ → R),
      1 ≤ m 0 → StrictMono m → AdicCauchy (composition m q) := by
  sorry

end OMA.S_arxiv_2611_32003