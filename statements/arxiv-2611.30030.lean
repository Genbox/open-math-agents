import Mathlib

/-!
# Cardinality of cyclic blocks

Source: https://arxiv.org/abs/2611.30030, Lemma 4.2.
Yeyuan Chen, Mahdi Cheraghchi, King-Siong Si, and Zihan Zhang use blocks
of consecutive residues to distribute agreement. This formalizes the lemma's
assertion that each block has the requested size; the separate assertion on
balanced incidence across blocks is not included. Residues and block indices
are zero-based rather than one-based.
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_arxiv_2611_30030

/-- The i-th consecutive cyclic block of length l in a cycle of size r. -/
def cyclicBlock (r l i : ℕ) : Finset ℕ :=
  (Finset.range l).image fun j => (i * l + j) % r

theorem main : ∀ r l i : ℕ, 0 < l → l ≤ r → (cyclicBlock r l i).card = l := by
  sorry

end OMA.S_arxiv_2611_30030