import Mathlib

/-!
# Possible numbers of open sets of a topology on a small finite set
For a finite set X of n elements the question asks which numbers m can be the number of
open sets of a topology on X. It records the data: for n = 2 the values m = 2, 3, 4 occur
and for n = 3 the values m = 2, ..., 6 and 8 occur while m = 7 does not. This file
formalizes exactly these two special cases (n = 2 and n = 3). A topology on `Fin n` is
modelled as a finite family of subsets containing the empty set and the whole set and
closed under binary unions and intersections (equivalent to a topology on a finite set).
The case n = 4 and the general question are not formalized.

Source: https://mathoverflow.net/questions/447280
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_447280

/-- A family of subsets of `Fin n` is the family of open sets of a topology. -/
def IsOpenFam {n : ℕ} (τ : Finset (Finset (Fin n))) : Prop :=
  ∅ ∈ τ ∧ Finset.univ ∈ τ ∧ (∀ A ∈ τ, ∀ B ∈ τ, A ∪ B ∈ τ) ∧ (∀ A ∈ τ, ∀ B ∈ τ, A ∩ B ∈ τ)

theorem main :
    {m : ℕ | ∃ τ : Finset (Finset (Fin 2)), IsOpenFam τ ∧ τ.card = m} = {2, 3, 4} ∧
    {m : ℕ | ∃ τ : Finset (Finset (Fin 3)), IsOpenFam τ ∧ τ.card = m} = {2, 3, 4, 5, 6, 8} := by sorry

end OMA.S_mo_447280
