import Mathlib

/-!
# Word subtraction games with a finite subtraction set have regular position languages

Source: https://arxiv.org/abs/2611.09157, Theorem 2.9 and Corollary 2.10
(a note on word subtraction games, 2026)
Credit: @Genbox

In the word subtraction game `WordSubtraction(S)` over a finite alphabet, a position is a word
`w`, and a move goes from `w` to `u` whenever `w = u ++ s` with `s ∈ S` (the paper's `w = us`),
where the empty word is not in `S`, so every move shortens the word. Under normal play a
position is an N-position (next player wins) iff some move leads to a position that is not
an N-position (equivalently a P-position, by the Partition Theorem); `IsN S w` below is that
recursion, well founded because `s ≠ []`.

Theorem 2.9: if `S ⊆ Σ⁺` is finite, the N-position language `L_N(S)` is regular.
Corollary 2.10: so is the P-position language `L_P(S) = Σ* \ L_N(S)`.
`main` states both. Regularity is Mathlib's `Language.IsRegular` (finite DFA); the
alphabet is a `Fintype`, as in the paper.
-/

namespace OMA.S_arxiv_2611_09157

/-- N-positions of `WordSubtraction(S)`: `w` is an N-position iff there is a legal move
`w = u ++ s` (`s ∈ S`, `s ≠ []`) to a position `u` that is not an N-position. -/
def IsN {α : Type} (S : Set (List α)) : List α → Prop
  | w => ∃ u s : List α, ∃ (_ : w = u ++ s) (_ : s ∈ S) (_ : s ≠ []), ¬ IsN S u
termination_by w => w.length
decreasing_by
  subst_vars
  simp only [List.length_append]
  have := List.length_pos_of_ne_nil ‹s ≠ []›
  omega

/-- Theorem 2.9 and Corollary 2.10 of arXiv:2611.09157. -/
theorem main : ∀ (α : Type) [Fintype α] (S : Set (List α)), S.Finite → [] ∉ S →
    Language.IsRegular {w : List α | IsN S w} ∧ Language.IsRegular {w : List α | ¬ IsN S w} := by
  sorry

end OMA.S_arxiv_2611_09157
