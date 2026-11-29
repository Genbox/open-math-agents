import Mathlib

/-!
# Additive boxes under addition and multiplication

Source: https://arxiv.org/abs/2611.30174, Lemma 5.3, first two inclusions.
Sian Fang, Danqing He, and Xinyu Zhu show that their additive boxes of
algebraic integers are stable under addition and multiplication with the
corresponding bounds. This states those inclusions for arbitrary real ring
homomorphisms, which includes the embeddings of a totally real number field.
The lemma's separate assertions about multiplicative boxes of units are omitted.
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_arxiv_2611_30174

def inBox {R I : Type} [CommRing R] (σ : I → R →+* ℝ) (X : ℝ) (x : R) : Prop :=
  ∀ i, |σ i x| ≤ X

theorem main : ∀ (R I : Type) [CommRing R] (σ : I → R →+* ℝ)
    (X Y : ℝ), 1 ≤ X → 1 ≤ Y → ∀ x y : R,
    inBox σ X x → inBox σ Y y →
    inBox σ (X + Y) (x + y) ∧ inBox σ (X * Y) (x * y) := by
  sorry

end OMA.S_arxiv_2611_30174