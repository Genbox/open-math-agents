import Mathlib

/-!
# Links of minimum degree and exact covering numbers

Source: https://arxiv.org/abs/2610.31696, Proposition 6.
Author: Alfonso Gippini Requeijo.

In a uniform block family, if every point has degree at least d and v(d+1) exceeds the total number bk of incidences, some point has degree exactly d. This generalizes the proposition from coverings to arbitrary uniform block families.
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_arxiv_2610_31696

open Finset

def degree {v b : ℕ} (B : Fin b → Finset (Fin v)) (x : Fin v) : ℕ :=
  (univ.filter fun i => x ∈ B i).card

theorem main : ∀ (v k b d : ℕ) (B : Fin b → Finset (Fin v)),
    (∀ i, (B i).card = k) → (∀ x, d ≤ degree B x) →
    v * (d + 1) > b * k → ∃ x, degree B x = d := by
  sorry

end OMA.S_arxiv_2610_31696