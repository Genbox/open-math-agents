import Mathlib

/-!
# Propagation of upper regularity
Source: https://arxiv.org/abs/2611.33856, Lemma 3.3
Authors: Ali Raza Jatoi, Xiaosheng Zhuang
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.

Lemma 3.3 is formalized for finite lists of points in an arbitrary metric
space. A list records multiplicities, and its concatenation represents the
multiset union. Open balls play the role of spherical caps.
-/

namespace OMA.S_arxiv_2611_33856

noncomputable def regular {X : Type} [MetricSpace X]
    (Y : List X) (t K : ℝ) (d : ℕ) : Prop :=
  ∀ (z : X) (r : ℝ), 0 < r →
    ((Y.filter (fun y => dist y z < r)).length : ℝ) ≤ K * (1 + r*t)^d

theorem main :
  ∀ (X : Type) [MetricSpace X] (Y Z : List X) (s t K L : ℝ) (d : ℕ),
    0 ≤ s → s ≤ t → 0 ≤ K →
    regular Y s K d → regular Z t L d →
    regular (Y ++ Z) t (K + L) d := by
  sorry

end OMA.S_arxiv_2611_33856