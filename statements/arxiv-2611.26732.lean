import Mathlib

/-!
# A local power-graph count in a cyclic prime-power subgroup

Source: https://arxiv.org/abs/2611.26732, Lemma 6.1.
Authors: Zahra Rabiei and Mohammad A. Iranmanesh.

If a nonidentity element s of a finite group belongs to a unique maximal
cyclic subgroup M and M is a p-group, then the set of g power-adjacent
to sg is exactly M. Its size is therefore the order of M.
-/

namespace OMA.S_arxiv_2611_26732

def omegaSet {G : Type} [Group G] (s : G) : Set G :=
  {g | g ∈ Subgroup.zpowers (s * g) ∨ s * g ∈ Subgroup.zpowers g}

noncomputable def localCount {G : Type} [Group G] (s : G) : ℕ :=
  Nat.card (omegaSet s)

theorem main :
    ∀ {G : Type} [Group G] [Finite G] (s : G) (M : Subgroup G) (p : ℕ) [Fact p.Prime],
    s ≠ 1 → s ∈ M → IsCyclic M → IsPGroup p M →
    (∀ H : Subgroup G, s ∈ H → Maximal (fun K : Subgroup G => IsCyclic K) H → H = M) →
    omegaSet s = (M : Set G) ∧ localCount s = Nat.card M := by
  sorry

end OMA.S_arxiv_2611_26732