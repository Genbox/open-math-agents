import Mathlib

/-!
# The Minimum Number of Samples in the Labeled Coupon Collector Problem

Source: https://arxiv.org/abs/2610.32251, Lemma 14.
Authors: Andrew Tan, Daniella Bar-Lev, Ryan Gabrys, Zohar Yakhini, and Paul H. Siegel.

The Type-I minimum number of k-element samples that separates n coupons equals the corresponding minimum for (n-k)-element samples. A family is represented by an indexed list of samples; repeated samples do not change the minimum.
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_arxiv_2610_32251

open Finset

def admissible (n k m : ℕ) : Prop :=
  ∃ S : Fin m → Finset (Fin n),
    (∀ i, (S i).card = k) ∧
    (∀ x y : Fin n, x ≠ y → ∃ i, (x ∈ S i) ≠ (y ∈ S i))

noncomputable def minSamples (n k : ℕ) : ℕ := sInf {m | admissible n k m}

theorem main : ∀ n k : ℕ, 0 < k → k < n → minSamples n k = minSamples n (n-k) := by
  sorry

end OMA.S_arxiv_2610_32251