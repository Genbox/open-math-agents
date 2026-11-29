import Mathlib

/-!
# Integral means of Fibonacci numbers

Source: https://arxiv.org/abs/2611.32519, Proposition 2.12, first identity
Authors: Sagar Mandal and Mohan.
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

The first identity of Proposition 2.12 is written without division: twice the
sum of F₃, F₆, ..., F₃ₙ, plus one, equals F₃ₙ₊₂. It also holds at n = 0.
The other two identities in the proposition are not included.
-/
namespace OMA.S_arxiv_2611_32519

theorem main : ∀ n : ℕ,
    2 * (∑ i ∈ Finset.range n, Nat.fib (3 * (i + 1))) + 1 = Nat.fib (3 * n + 2) := by
  sorry
end OMA.S_arxiv_2611_32519