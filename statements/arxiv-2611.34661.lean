import Mathlib

/-!
# Rows of a two-variable recurrence
Source: https://arxiv.org/abs/2611.34661, proof of Lemma 3.4, equation (3.8)
Authors: Rajkamal Nailwal, Aljaz Zalar
Formalization: AI-generated with Codex (model gpt-6), submitted by @Genbox.

This formalizes the iteration formula for an array satisfying the paper's
recurrence. It applies to arbitrary initial rows, without asserting the
subsequent polynomiality or weighted-summability conclusions.
-/

namespace OMA.S_arxiv_2611_34661

def row (a : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0, m => a m
  | n+1, m => 2 * row a n m - row a n (m+1)

theorem main :
    ∀ b : ℕ → ℕ → ℂ,
      (∀ m n, 2 * b m n = b (m+1) n + b m (n+1)) →
      ∀ m n, b m n = row (fun k => b k 0) n m := by
  sorry

end OMA.S_arxiv_2611_34661