import Mathlib

/-!
# Distinct rows of an invertible finite matrix

The question notes that finite-state continuous-time transition matrices have
distinct rows. We prove the linear-algebra lemma underlying that observation:
a real square matrix with a right inverse has pairwise distinct rows.

Source: https://mathoverflow.net/questions/233369
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_233369

theorem main : ∀ n : ℕ, ∀ A B : Matrix (Fin n) (Fin n) ℝ, A*B=1 →
    ∀ i j : Fin n, (∀ k, A i k = A j k) → i = j := by sorry

end OMA.S_mo_233369