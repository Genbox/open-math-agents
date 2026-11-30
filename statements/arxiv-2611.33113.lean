import Mathlib

/-!
# Reduction of a gap-free multidegree
Source: https://arxiv.org/abs/2611.33113, Lemma 4.5
Author: Lawren M. Smithline
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.

Lemma 4.5 is formalized using finite indexed integer vectors. Gap-freeness
means every integer between two occurring values also occurs. The deleted
vector is represented by restricting to indices different from p.
-/

namespace OMA.S_arxiv_2611_33113

def GapFree {α : Type} (a : α → ℤ) : Prop :=
  ∀ i j z, a i ≤ z → z ≤ a j → ∃ k, a k = z

theorem main :
  ∀ (n : ℕ) (a b : Fin n → ℤ) (p : Fin n),
    2 ≤ n → GapFree a → GapFree b →
    (∀ j, b j ≤ a j) → b p < a p →
    (∀ j, b j < a j → a j ≤ a p) →
    (∃ j, j ≠ p ∧ a j ≤ a p) ∧
    GapFree (fun j : {j : Fin n // j ≠ p} => a j.1) ∧
    GapFree (fun j => a j - if j = p then 1 else 0) ∧
    (∀ j, b j ≤ a j - if j = p then 1 else 0) := by
  sorry

end OMA.S_arxiv_2611_33113