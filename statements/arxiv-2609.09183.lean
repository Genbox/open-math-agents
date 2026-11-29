import Mathlib

/-!
# A note on idempotents in quandle rings

Source: https://arxiv.org/abs/2609.09183, Lemma 2.1
Authors: Dilpreet Kaur and Pushpendra Singh.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For n > 0 the sum over r mod n of ζ^(r(x-y)), with ζ=exp(2πi/n), is n
when x=y and zero otherwise. ZMod.stdAddChar is the same standard complex
additive character and implements the displayed powers of ζ.
-/
namespace OMA.S_arxiv_2609_09183

theorem main : ∀ (n : ℕ) [NeZero n] (x y : ZMod n),
    (∑ r : ZMod n, ZMod.stdAddChar (r*(x-y))) = if x=y then (n : ℂ) else 0 := by
  sorry
end OMA.S_arxiv_2609_09183