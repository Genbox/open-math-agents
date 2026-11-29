import Mathlib

/-!
# Euclidean triangles associated with Diophantine D(4)-triples

Source: https://arxiv.org/abs/2609.38544, Corollary 4.2, converse construction
Authors: Marija Bliznac Trebješanin and Jelena Pleština.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

The converse construction in Corollary 4.2 takes r ≥ 4 and positive a < b
with ab = r²-4 and b-a < r, and puts c = a+b+2r. The three products
ab+4, ac+4, bc+4 are the displayed squares; r, r+a, r+b are ordered and
satisfy the strict triangle inequality. The converse classification and
uniqueness are not included.
-/
namespace OMA.S_arxiv_2609_38544

theorem main : ∀ r a b : ℤ, 4 ≤ r → 0 < a → a < b → b-a < r → a*b = r^2-4 →
    let c := a+b+2*r
    a*b+4 = r^2 ∧ a*c+4 = (a+r)^2 ∧ b*c+4 = (b+r)^2 ∧
    r < r+a ∧ r+a < r+b ∧ r+(r+a) > r+b := by
  sorry
end OMA.S_arxiv_2609_38544