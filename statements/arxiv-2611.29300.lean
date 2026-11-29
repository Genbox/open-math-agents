import Mathlib

/-!
# Finite Abel summation

Source: https://arxiv.org/abs/2611.29300, Lemma 2.1.
Takumi Maesaka records Abel's finite summation-by-parts identity. Here the
integer interval starts at m and has length n, so its upper endpoint is m+n;
the identity is stated over an arbitrary commutative ring.
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_arxiv_2611_29300

theorem main : ∀ (R : Type) [CommRing R] (A B : ℤ → R) (m : ℤ) (n : ℕ),
    (∑ j ∈ Finset.range n, B (m + j) * (A (m + j) - A (m + j - 1))) =
      A (m + n - 1) * B (m + n) - A (m - 1) * B m +
        ∑ j ∈ Finset.range n, A (m + j) * (B (m + j) - B (m + j + 1)) := by
  sorry

end OMA.S_arxiv_2611_29300