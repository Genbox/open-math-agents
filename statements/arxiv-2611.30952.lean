import Mathlib

/-!
# A matrix obstruction modulo four
Source: https://arxiv.org/abs/2611.30952, Lemma 6.2
Authors: Charles De Clercq
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.

The explicit consequence over the integers modulo four of Lemma 6.2 is
formalized. A 3 by 4 matrix with zero diagonal entries, all other entries
units, and the four specified minors zero cannot exist. The entries are
named individually and the determinants are expanded.
-/

namespace OMA.S_arxiv_2611_30952

theorem main :
  ∀ a b c d e f g h i : ZMod 4,
    IsUnit a → IsUnit b → IsUnit c → IsUnit d → IsUnit e →
    IsUnit f → IsUnit g → IsUnit h → IsUnit i →
    d*i-f*g=0 → a*i-c*h=0 → b*f-c*e=0 → a*e*g+b*d*h=0 → False := by
  sorry

end OMA.S_arxiv_2611_30952