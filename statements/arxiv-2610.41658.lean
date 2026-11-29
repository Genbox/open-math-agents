import Mathlib

/-!
# Estimates of Lucas series and expansions in non-integer bases

Source: https://arxiv.org/abs/2610.41658, Lemma 2.1, identity (2.3)
Authors: Vilmos Komornik and Marco Pedicini.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For the sequence F₀=0, F₁=1, F_(n+2)=pF_(n+1)+F_n, the determinant
identity is F_i F_(j+1) - F_(i+1) F_j = (-1)^j F_(i-j) for i ≥ j.
Writing i=j+k avoids natural-number subtraction. The addition identity (2.2)
in the same lemma is not included.
-/
namespace OMA.S_arxiv_2610_41658

def seq (p : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n+2 => p*seq p (n+1)+seq p n

theorem main : ∀ (p : ℤ), 2 ≤ p → ∀ j k : ℕ,
    seq p (j+k) * seq p (j+1) - seq p (j+k+1) * seq p j = (-1 : ℤ)^j * seq p k := by
  sorry
end OMA.S_arxiv_2610_41658