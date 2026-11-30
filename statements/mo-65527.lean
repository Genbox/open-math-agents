import Mathlib

/-!
# An elementary bound for an exponential moment

For arbitrary complex coefficients of modulus at most one and arbitrary real
phases, the 2k-th moment of M exponential sums with N terms is at most
M N^(2k). Taking phases 2π α mn gives the sum in the question (with the
natural shift between zero-based and one-based indices). This elementary
estimate is uniform in α; it does not assert the sharper rational bound.

Source: https://mathoverflow.net/questions/65527
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_65527

noncomputable def moment (M N k : ℕ) (a : ℕ → ℂ) (θ : ℕ → ℕ → ℝ) : ℝ :=
  ∑ m ∈ Finset.range M, ‖∑ n ∈ Finset.range N,
    a n * Complex.exp ((θ m n : ℂ) * Complex.I)‖ ^ (2*k)

theorem main : ∀ (M N k : ℕ) (a : ℕ → ℂ) (θ : ℕ → ℕ → ℝ),
    (∀ n, ‖a n‖ ≤ 1) → moment M N k a θ ≤ (M : ℝ) * (N : ℝ) ^ (2*k) := by sorry

end OMA.S_mo_65527