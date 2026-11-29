import Mathlib

/-!
# Linearity of the polynomial-weighted denumerant
Gerardo Ballesio, Lemma 1.2: the weighted denumerant for a finite polynomial
is the corresponding linear combination of monomial-weighted denumerants.
Solutions are represented by coordinates in Fin(n.toNat+1); positive
coefficients ensure this contains every nonnegative solution, and a negative
n gives no solutions. The finite index set records the polynomial support.

Source: https://arxiv.org/abs/2611.25316, Lemma 1.2
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_arxiv_2611_25316

noncomputable def reps (k : ℕ) (a : Fin k → ℕ) (n : ℤ) :
    Finset (Fin k → Fin (n.toNat+1)) := by
  classical
  exact Finset.univ.filter fun x => (∑ i : Fin k, (a i : ℤ) * (x i).val) = n

def mono {k n : ℕ} (x : Fin k → Fin (n+1)) (α : Fin k → ℕ) : ℝ :=
  ∏ i : Fin k, ((x i).val : ℝ) ^ (α i)

theorem main : ∀ (k : ℕ) (a : Fin k → ℕ) (n : ℤ)
    (Λ : Finset (Fin k → ℕ)) (p : (Fin k → ℕ) → ℝ),
    1 ≤ k → (∀ i, 0 < a i) →
    ((∑ x ∈ reps k a n, ∑ α ∈ Λ, p α * mono x α) =
      ∑ α ∈ Λ, p α * (∑ x ∈ reps k a n, mono x α)) ∧
    (∀ x : Fin k → ℕ, (∑ i : Fin k, (a i : ℤ) * (x i : ℤ)) = n →
      ∀ i, x i ≤ n.toNat) := by sorry

end OMA.S_arxiv_2611_25316