import Mathlib

/-!
# Mixed parity among five coordinates
Source: https://arxiv.org/abs/2611.30885, proof of Lemma 1.9
Author: Zhixing Li
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.

The mixed-parity counting assertion in the proof of Lemma 1.9 is
formalized: among five coordinates of mixed parity, at least four unordered
pairs have opposite parity. When the other vector has odd coordinates these
pairs correspond exactly to the odd two-by-two minors. The lattice bound
itself is not included.
-/

namespace OMA.S_arxiv_2611_30885

theorem main :
  ∀ u : Fin 5 → Bool, (∃ i j, u i ≠ u j) →
    4 ≤ ((Finset.univ ×ˢ Finset.univ).filter
      (fun ij : Fin 5 × Fin 5 => ij.1 < ij.2 ∧ u ij.1 ≠ u ij.2)).card := by
  sorry

end OMA.S_arxiv_2611_30885