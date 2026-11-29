import Mathlib

/-!
# Sparse lifts of q-linearized permutation polynomials

Source: https://arxiv.org/abs/2610.16619, Lemma 2.2
Author: Yi Li.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

Put M = 1+q+...+q^(n-1) and eᵢ = 1+q+...+q^(i-1). For 0 ≤ i,j < n,
the paper proves eᵢ+qⁱeⱼ ≡ e_(i+j mod n) modulo M. The statement works
for every natural q ≥ 2, extending the prime-power setting of the paper.
-/
namespace OMA.S_arxiv_2610_16619

def modulus (q n : ℕ) : ℕ := ∑ i ∈ Finset.range n, q^i

def exponent (q n i : ℕ) : ZMod (modulus q n) :=
  ∑ j ∈ Finset.range i, (q : ZMod (modulus q n))^j

theorem main : ∀ q n i j : ℕ, 2 ≤ q → 1 ≤ n → i < n → j < n →
    exponent q n i + (q : ZMod (modulus q n))^i * exponent q n j =
      exponent q n ((i+j)%n) := by
  sorry
end OMA.S_arxiv_2610_16619