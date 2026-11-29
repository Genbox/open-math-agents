import Mathlib

/-!
# Complexity of liveness in ring Petri nets and of halting in chip-firing on simple digraphs

Source: https://arxiv.org/abs/2610.23523, Lemma 2.3.
Authors: Eike Best, Raymond Devillers, Petr Jančar, and Matěj Ošťádal.

In a token-conserving ring with positive weights, a transition-count vector is an invariant exactly when all products of a weight and its transition count are equal. The invariants are precisely the nonnegative multiples of the vector whose i-th entry is the least common multiple of the weights divided by the i-th weight. The all-pairs condition is equivalent to the ring's adjacent balance equations.
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_arxiv_2610_23523

open Finset

noncomputable def commonMultiple {n : ℕ} (a : Fin n → ℕ) : ℕ := univ.lcm a

def invariant {n : ℕ} (a x : Fin n → ℕ) : Prop :=
  ∀ i j, a i * x i = a j * x j

theorem main : ∀ (n : ℕ) (a : Fin n → ℕ), 0 < n → (∀ i, 0 < a i) →
    invariant a (fun i => commonMultiple a / a i) ∧
    ∀ x, invariant a x ↔ ∃ k, ∀ i, x i = k * (commonMultiple a / a i) := by
  sorry

end OMA.S_arxiv_2610_23523