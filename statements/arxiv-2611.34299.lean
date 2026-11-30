import Mathlib

/-!
# Cooperative colorings of cycle factors

Source: https://arxiv.org/abs/2611.34299, Lemma 3.4 (Cooperative colorings of cycles and uniform cycle factors).

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Graphs `G₁, G₂` on a common vertex set `V` have a cooperative coloring if there are sets `I₁, I₂`
with `I₁` independent in `G₁`, `I₂` independent in `G₂` and `V = I₁ ∪ I₂`. A `C_ℓ`-factor is a graph
that is a disjoint union of `ℓ`-cycles covering its vertex set; here this is made explicit by an
identification `V ≃ Fin m × Fin ℓ` under which two vertices are adjacent exactly when they lie in the
same block and are adjacent in `cycleGraph ℓ` inside the block.

Lemma 3.4 of the paper: for every `ℓ ≥ 3` there are two `C_ℓ`-factors on a common vertex set with
no cooperative coloring (so the cooperative chromatic number of `C_ℓ`-factors is at least three).
Only this lemma is formalized, not Theorem 1.3 or Theorem 1.4 of the paper.
-/

namespace OMA.S_arxiv_2611_34299

/-- `G` is a disjoint union of `ℓ`-cycles: `m` blocks, each carrying a copy of `cycleGraph ℓ`. -/
def IsCycleFactor {V : Type} (ℓ : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ (m : ℕ) (e : V ≃ Fin m × Fin ℓ), ∀ u v,
    G.Adj u v ↔ (e u).1 = (e v).1 ∧ (SimpleGraph.cycleGraph ℓ).Adj (e u).2 (e v).2

/-- A cooperative coloring of `G₁, G₂`: independent sets `I₁ ⊆ G₁`, `I₂ ⊆ G₂` covering the vertices. -/
def HasCooperativeColoring {V : Type} (G₁ G₂ : SimpleGraph V) : Prop :=
  ∃ I₁ I₂ : Set V, G₁.IsIndepSet I₁ ∧ G₂.IsIndepSet I₂ ∧ I₁ ∪ I₂ = Set.univ

/-- Lemma 3.4: for every `ℓ ≥ 3` there are two `C_ℓ`-factors on a common vertex set with no
cooperative coloring. -/
theorem main :
    ∀ ℓ : ℕ, 3 ≤ ℓ → ∃ (V : Type) (_ : Fintype V) (G₁ G₂ : SimpleGraph V),
      IsCycleFactor ℓ G₁ ∧ IsCycleFactor ℓ G₂ ∧ ¬ HasCooperativeColoring G₁ G₂ := by
  sorry

end OMA.S_arxiv_2611_34299
