import Mathlib

/-!
# Recognizing pointwise fixed subsets of a monoid
Marco Damele and Andrea Loi, Lemma 3.1, left-handed form: for a nonempty
subset X of a monoid and Uₓ={1,x}, left multiplication by x fixes every
point of X exactly when X is the unique nonempty Y with UₓY=X. The union
with the image of left multiplication is exactly UₓY.

Source: https://arxiv.org/abs/2611.27457, Lemma 3.1
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_arxiv_2611_27457

theorem main : ∀ (M : Type*) [Monoid M] (x : M) (X : Set M), X.Nonempty →
    ((∀ t ∈ X, x*t=t) ↔
      (X ∪ (fun t => x*t) '' X = X ∧
        ∀ Y : Set M, Y.Nonempty → Y ∪ (fun t => x*t) '' Y = X → Y=X)) := by sorry

end OMA.S_arxiv_2611_27457