import Mathlib

/-!
# (m, n)-mixed-power difference factor absorbing ideals of commutative rings

Source: https://arxiv.org/abs/2611.35254, Section 2 (Proposition 2.6, Proposition 2.7, Proposition 2.10, Corollary 2.11).
Authors: Omar H. Taha, Akram Salim, Hwankoo Kim.

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

For `n ≥ 2`, `k ≥ 1` and `m = k n`, a proper ideal `I` of a commutative ring `R` is
`(m, n)`-mpdf if `a^(k n) - b^n ∈ I` implies `a^k - b ∈ I` or `F_{k,n}(a, b) ∈ I`, where
`F_{k,n}(a, b) = ∑_{i=0}^{n-1} a^(k (n-1-i)) b^i` (so `a^(k n) - b^n = (a^k - b) F_{k,n}(a, b)`).

`main` states, for every commutative ring `R`:
* Prop. 2.6 (a): every prime ideal is `(k n, n)`-mpdf;
* Prop. 2.6 (b): a proper ideal `I` such that `x ↦ x^n` is injective on `R / I` is `(k n, n)`-mpdf;
* Prop. 2.7: if `I` is `(k n, n)`-mpdf and `k ∣ k'` then `I` is `(k' n, n)`-mpdf;
* Prop. 2.10: if `I` is `(k n, n)`-mpdf and `c^n ∈ I` then `c^(n-1) ∈ I`;
* Cor. 2.11 (second part): every `(2 k, 2)`-mpdf ideal is radical.
Not covered: the later results of the paper (products, localization, primary ideals, examples).
-/

namespace OMA.S_arxiv_2611_35254

/-- The cofactor `F_{k,n}(a, b) = ∑_{i < n} a^(k (n-1-i)) b^i`. -/
def cofactor {R : Type} [CommRing R] (k n : ℕ) (a b : R) : R :=
  ∑ i ∈ Finset.range n, a ^ (k * (n - 1 - i)) * b ^ i

/-- `I` is an `(k n, n)`-mixed-power difference factor absorbing ideal. -/
def IsMpdf {R : Type} [CommRing R] (k n : ℕ) (I : Ideal R) : Prop :=
  I ≠ ⊤ ∧ ∀ a b : R, a ^ (k * n) - b ^ n ∈ I → a ^ k - b ∈ I ∨ cofactor k n a b ∈ I

theorem main : ∀ (R : Type) [CommRing R],
    (∀ k n : ℕ, 1 ≤ k → 2 ≤ n → ∀ P : Ideal R, P.IsPrime → IsMpdf k n P) ∧
    (∀ k n : ℕ, 1 ≤ k → 2 ≤ n → ∀ I : Ideal R, I ≠ ⊤ →
      Function.Injective (fun x : R ⧸ I => x ^ n) → IsMpdf k n I) ∧
    (∀ k k' n : ℕ, 1 ≤ k → 2 ≤ n → k ∣ k' → ∀ I : Ideal R, IsMpdf k n I → IsMpdf k' n I) ∧
    (∀ k n : ℕ, 1 ≤ k → 2 ≤ n → ∀ I : Ideal R, IsMpdf k n I →
      ∀ c : R, c ^ n ∈ I → c ^ (n - 1) ∈ I) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ I : Ideal R, IsMpdf k 2 I → I.radical = I) := by
  sorry

end OMA.S_arxiv_2611_35254
