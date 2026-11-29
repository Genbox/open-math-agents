import Mathlib

/-!
# A noncrossing graph lemma
Source: https://arxiv.org/abs/2611.32999, Lemma 3.1
Authors: Mykhaylo Tyomkyn
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.

The first assertion of Lemma 3.1 is formalized: for two ordered vertices with
two distinct common neighbours, if the four incident edges share a colour
and no same-coloured edges alternate, exactly one neighbour lies strictly
between the two vertices. The relation represents edges of that colour; the
ordering is represented by integers. The subsequent K₂,₃ consequence is not
included.
-/

namespace OMA.S_arxiv_2611_32999

theorem main :
    ∀ (E : ℤ → ℤ → Prop),
      (∀ x y, E x y → E y x) →
      (∀ x, ¬ E x x) →
      (∀ w x y z, w < x → x < y → y < z → E w y → E x z → False) →
      ∀ a b c d, a < b → c ≠ d →
        E a c → E a d → E b c → E b d →
        ((a < c ∧ c < b) ∧ ¬ (a < d ∧ d < b)) ∨
        ((a < d ∧ d < b) ∧ ¬ (a < c ∧ c < b)) := by
  sorry

end OMA.S_arxiv_2611_32999