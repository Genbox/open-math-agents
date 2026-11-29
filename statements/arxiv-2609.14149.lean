import Mathlib

/-!
# Patterns in the Markov numbers and their generalizations
Source: https://arxiv.org/abs/2609.14149, Lemma 2.4
Author: Cormac O'Sullivan
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The edge-well case of Lemma 2.4: its local triple has discriminator
less than four. The separate vertex-well case is not included.
-/
namespace OMA.S_arxiv_2609_14149

def discriminator (r s t : ℝ) : ℝ := r^2 + s^2 + t^2 - r*s*t

theorem main : ∀ r s t : ℝ, 2 < s → 2 < t → s*t = 2*r →
    discriminator r s t < 4 := by
  sorry

end OMA.S_arxiv_2609_14149