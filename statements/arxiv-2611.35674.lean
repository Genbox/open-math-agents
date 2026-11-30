import Mathlib

/-!
# Boolean shifts of interior lattice points
Source: https://arxiv.org/abs/2611.35674, proof of Lemma 5.1
Authors: Masato Konoike, Sora Miyashita, Koichiro Tani
Formalization: AI-generated with Codex (model gpt-6), submitted by @Genbox.

This formalizes the lattice inclusion used in the proof: adding a binary
vector to an interior integer point preserves all difference bounds. The
subsequent statement about harmonic algebras is not asserted here.
-/

namespace OMA.S_arxiv_2611_35674

theorem main :
    ∀ {ι : Type} (R : ι → ι → Prop) (lo hi : ι → ι → ℤ)
      (x e : ι → ℤ),
      (∀ i, 0 ≤ e i ∧ e i ≤ 1) →
      (∀ i j, R i j → lo i j + 1 ≤ x j - x i ∧ x j - x i ≤ hi i j - 1) →
      ∀ i j, R i j → lo i j ≤ (x j + e j) - (x i + e i) ∧
        (x j + e j) - (x i + e i) ≤ hi i j := by
  sorry

end OMA.S_arxiv_2611_35674