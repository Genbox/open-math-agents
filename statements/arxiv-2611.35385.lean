import Mathlib

/-!
# A factorization of the cyclic group of order 21
Source: https://arxiv.org/abs/2611.35385, Example 1.11
Authors: Donald L. Kreher, Shuxing Li, Douglas R. Stinson
Formalization: AI-generated with Codex (model gpt-6), submitted by @Genbox.

This formalizes the stated (3,4)-fold factorization: the two given sets each
have eight elements, their sums represent zero four times, and every other
residue three times. The canonical-form calculation is not asserted here.
-/

namespace OMA.S_arxiv_2611_35385

def S : Finset (Fin 21) := {0, 1, 2, 3, 5, 7, 17, 19}
def T : Finset (Fin 21) := {0, 7, 8, 10, 11, 18, 19, 20}

theorem main :
    S.card = 8 ∧ T.card = 8 ∧
      ∀ z : Fin 21, (∑ x ∈ S, ∑ y ∈ T, if x + y = z then 1 else 0 : ℕ) =
        if z = 0 then 4 else 3 := by
  sorry

end OMA.S_arxiv_2611_35385