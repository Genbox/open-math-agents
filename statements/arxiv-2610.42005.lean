import Mathlib

/-!
# The disjoint-differences criterion for translational tilings
Samuel J. Ferguson and Joshua Iosevich, Tiling without a subspace complement:
a sharp counterexample in dimension nine over the field with two elements,
Lemma 2.2. The main equivalence is generalized from vector spaces over F₂ to
arbitrary finite abelian groups, using differences in place of characteristic-two
sums. The separate subspace corollary is not included.

Source: https://arxiv.org/abs/2610.42005, Lemma 2.2
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_arxiv_2610_42005

theorem main : ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A T : Finset G), A.Nonempty → T.Nonempty →
    ((∀ g : G, ∃! p : {a // a ∈ A} × {t // t ∈ T}, p.1.val + p.2.val = g) ↔
    A.card * T.card = Fintype.card G ∧
      (∀ a ∈ A, ∀ a' ∈ A, ∀ t ∈ T, ∀ t' ∈ T,
        a - a' = t - t' → a - a' = 0)) := by sorry

end OMA.S_arxiv_2610_42005