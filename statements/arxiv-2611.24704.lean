import Mathlib

/-!
# Monomial similarity preserves reciprocal-matrix efficiency

Source: https://arxiv.org/abs/2611.24704, Lemma 3.
Authors: Susana Furtado and Charles R. Johnson.

A positive diagonal scaling combined with a permutation preserves reciprocal
matrices and their consistency. It carries efficient weight vectors to the
efficient vectors of the transformed matrix. Monomial similarity is written
entrywise as a simultaneous permutation and row-to-column scaling ratio.
-/

namespace OMA.S_arxiv_2611_24704

def Reciprocal {ι : Type} (A : Matrix ι ι ℝ) : Prop :=
  (∀ i j, 0 < A i j) ∧ ∀ i j, A i j * A j i = 1

def Consistent {ι : Type} (A : Matrix ι ι ℝ) : Prop :=
  ∀ i j k, A i j * A j k = A i k

def Dominates {ι : Type} (A : Matrix ι ι ℝ) (v w : ι → ℝ) : Prop :=
  ∀ i j, |A i j - v i / v j| ≤ |A i j - w i / w j|

def Efficient {ι : Type} (A : Matrix ι ι ℝ) (w : ι → ℝ) : Prop :=
  (∀ i, 0 < w i) ∧ ∀ v, (∀ i, 0 < v i) → Dominates A v w →
    ∃ t : ℝ, 0 < t ∧ ∀ i, v i = t * w i

noncomputable def transformMatrix {ι : Type} (π : Equiv.Perm ι) (d : ι → ℝ)
    (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun i j => (d i / d j) * A (π i) (π j)

noncomputable def transformVector {ι : Type} (π : Equiv.Perm ι) (d : ι → ℝ)
    (w : ι → ℝ) : ι → ℝ :=
  fun i => d i * w (π i)

theorem main :
    ∀ {ι : Type} [Fintype ι] (A : Matrix ι ι ℝ) (π : Equiv.Perm ι) (d : ι → ℝ),
    Reciprocal A → (∀ i, 0 < d i) →
    let B := transformMatrix π d A
    Reciprocal B ∧ (Consistent A → Consistent B) ∧
      ∀ z, Efficient B z ↔ ∃ w, Efficient A w ∧ z = transformVector π d w := by
  sorry

end OMA.S_arxiv_2611_24704