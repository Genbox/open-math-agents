import Mathlib

/-!
# Range of the Walsh participation ratio of a switching function

Source: https://arxiv.org/abs/2611.33938, Proposition 22 (Algebraic Diversity of Switching Functions).

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

A switching function of `n` inputs is a Boolean function `f : (Fin n → Bool) → Bool`; put `N = 2 ^ n`.
Its Walsh transform is `W_f(a) = ∑_x (-1)^(f x + a·x)` where `a·x` is the parity of the number of
coordinates `i` with `a i = x i = true`. The participation ratio is
`D₂(f) = N⁴ / ∑_a W_f(a)⁴`. Proposition 22 of the paper says `1 ≤ D₂(f) ≤ N`, with `D₂(f) = 1` if and
only if `f` is affine and `D₂(f) = N` if and only if `f` is bent.

Formalization notes: `f` is affine when `f x = c ⊕ (a·x)` for some `a` and `c`. As in the proof in the
paper, "bent" is taken to mean a flat Walsh spectrum, `W_f(a)² = N` for every `a` (the paper's
definition of bent used in its Corollary 1). The statement is for every `n` (for `n = 0` both
equality cases hold simultaneously). All four claims of the proposition are formalized.
-/

namespace OMA.S_arxiv_2611_33938

/-- The sign `(-1)^b` of a Boolean. -/
def sgn (b : Bool) : ℤ := if b then -1 else 1

/-- The dot product `a · x` over `𝔽₂`, as a Boolean (parity of the overlap). -/
def dotParity {n : ℕ} (a x : Fin n → Bool) : Bool :=
  decide (Odd (Finset.univ.filter (fun i => a i = true ∧ x i = true)).card)

/-- The Walsh transform `W_f(a) = ∑_x (-1)^(f x + a·x)`. -/
def walsh {n : ℕ} (f : (Fin n → Bool) → Bool) (a : Fin n → Bool) : ℤ :=
  ∑ x : Fin n → Bool, sgn (f x) * sgn (dotParity a x)

/-- Affine switching function: `f x = c ⊕ a·x`. -/
def IsAffine {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ (a : Fin n → Bool) (c : Bool), ∀ x, f x = xor c (dotParity a x)

/-- Bent switching function: flat Walsh spectrum `W_f(a)² = 2^n`. -/
def IsBent {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ a, walsh f a ^ 2 = 2 ^ n

/-- The participation ratio `D₂(f) = N⁴ / ∑_a W_f(a)⁴`. -/
noncomputable def participationRatio {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  ((2 : ℝ) ^ n) ^ 4 / ((∑ a : Fin n → Bool, walsh f a ^ 4 : ℤ) : ℝ)

/-- Proposition 22: `1 ≤ D₂(f) ≤ N`; `D₂(f) = 1` iff `f` is affine; `D₂(f) = N` iff `f` is bent. -/
theorem main :
    ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
      1 ≤ participationRatio f ∧ participationRatio f ≤ (2 : ℝ) ^ n ∧
      (participationRatio f = 1 ↔ IsAffine f) ∧
      (participationRatio f = (2 : ℝ) ^ n ↔ IsBent f) := by
  sorry

end OMA.S_arxiv_2611_33938
