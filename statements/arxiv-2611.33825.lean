import Mathlib

/-!
# A bound on the number of visible task directions

Source: https://arxiv.org/abs/2611.33825, Proposition 6.7.
Author: Malik Amir.
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.

The eigenvalues of the finite-dimensional compression are represented by an
arbitrary indexed family, with multiplicities. Its trace is the sum of that
family. This states the full numerical bound of Proposition 6.7; the matrix
and the identification of its trace with the eigenvalue sum are not modeled.
The dimension is positive, as required for the mean in the proposition.
-/

namespace OMA.S_arxiv_2611_33825

noncomputable def countAbove {m : ℕ} (e : Fin m → ℝ) (t : ℝ) : ℕ :=
  ((Finset.univ : Finset (Fin m)).filter fun i => t ≤ e i).card

theorem main : ∀ (m : ℕ) (e : Fin m → ℝ) (M t : ℝ),
    0 < m → 0 ≤ t → t < M → (∀ i, 0 ≤ e i ∧ e i ≤ M) →
    max 0 (((∑ i, e i) / m - t) / (M - t)) ≤ (countAbove e t : ℝ) / m := by
  sorry

end OMA.S_arxiv_2611_33825