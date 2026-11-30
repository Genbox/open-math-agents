import Mathlib

/-!
# Spectral and arithmetic classifications of mixed-power difference factor absorbing ideals

Source: https://arxiv.org/abs/2611.32719, Lemma 2.4 (i) and (ii).
Authors: Omar H. Taha, Akram Salim, Hwankoo Kim.

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

For `n ≥ 2`, `k ≥ 1`, a proper ideal `I` of a commutative ring is `(k n, n)`-mpdf if
`a^(k n) - b^n ∈ I` implies `a^k - b ∈ I` or `F_{k,n}(a, b) ∈ I`, with
`F_{k,n}(a, b) = ∑_{i<n} a^(k (n-1-i)) b^i`. A nonzero ring `S` satisfies `MP_{k,n}` if its zero
ideal is `(k n, n)`-mpdf, i.e. `a^(k n) = b^n` implies `a^k = b` or `F_{k,n}(a,b) = 0`.

`main` formalises, for every commutative ring `R` and all `k ≥ 1`, `n ≥ 2`:
* Lemma 2.4 (i): a proper ideal `I` is `(k n, n)`-mpdf iff `R / I` satisfies `MP_{k,n}`;
* Lemma 2.4 (ii): `MP_{k,n}` passes to every subring (the subring is a nonzero ring since it
  contains `1 ≠ 0`) and to every nonzero localization at a submonoid.
Not covered: part (iii) and the rest of the paper.
-/

namespace OMA.S_arxiv_2611_32719

/-- The cofactor `F_{k,n}(a, b) = ∑_{i < n} a^(k (n-1-i)) b^i`. -/
def cofactor {R : Type} [CommRing R] (k n : ℕ) (a b : R) : R :=
  ∑ i ∈ Finset.range n, a ^ (k * (n - 1 - i)) * b ^ i

/-- Proper ideal that is `(k n, n)`-mixed-power difference factor absorbing. -/
def IsMpdf {R : Type} [CommRing R] (k n : ℕ) (I : Ideal R) : Prop :=
  I ≠ ⊤ ∧ ∀ a b : R, a ^ (k * n) - b ^ n ∈ I → a ^ k - b ∈ I ∨ cofactor k n a b ∈ I

/-- A nonzero commutative ring satisfies `MP_{k,n}`: its zero ideal is `(k n, n)`-mpdf. -/
def MP (k n : ℕ) (S : Type) [CommRing S] : Prop :=
  Nontrivial S ∧ ∀ a b : S, a ^ (k * n) = b ^ n → a ^ k = b ∨ cofactor k n a b = 0

theorem main : ∀ (R : Type) [CommRing R] (k n : ℕ), 1 ≤ k → 2 ≤ n →
    (∀ I : Ideal R, I ≠ ⊤ → (IsMpdf k n I ↔ MP k n (R ⧸ I))) ∧
    (MP k n R → ∀ T : Subring R, MP k n T) ∧
    (MP k n R → ∀ M : Submonoid R, Nontrivial (Localization M) → MP k n (Localization M)) := by
  sorry

end OMA.S_arxiv_2611_32719
