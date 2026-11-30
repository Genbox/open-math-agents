import Mathlib

/-!
# Galois group of the domination polynomial of a complete graph

Source: https://arxiv.org/abs/2611.37797, Proposition 4.1
(The inverse Galois problem for domination polynomials)
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

A vertex set `D` of a graph `G` is dominating if every vertex lies in `D` or is adjacent to a
vertex of `D`. The domination polynomial is `D(G, x) = ∑ x^{|D|}`, summed over all dominating sets
`D`. For the complete graph `K_n`, every nonempty vertex set is dominating, hence
`D(K_n, x) = (1 + x)^n - 1`. The paper's Proposition 4.1 states that for every `n ≥ 2` the Galois
group of `D(K_n, x)` over `ℚ` is isomorphic to `(ℤ/nℤ)^×` (the splitting field is `ℚ(ζ_n)`).

Formalization notes: `dominationPoly` is defined from the definition of a dominating set for an
arbitrary graph on `Fin n`; `main` is stated for `K_n = ⊤ : SimpleGraph (Fin n)` and says both that
`D(K_n, x) = (x + 1)^n - 1` and that the Galois group `Polynomial.Gal` of `D(K_n, x)` over `ℚ` is
isomorphic, as a group, to `(ZMod n)ˣ`. The star-graph results of the paper (Theorem 4.2) are not
covered.
-/

namespace OMA.S_arxiv_2611_37797

open Polynomial

/-- `D` is a dominating set of `G`: every vertex is in `D` or adjacent to a vertex of `D`. -/
def IsDominating {n : ℕ} (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) : Prop :=
  ∀ v : Fin n, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

open Classical in
/-- The domination polynomial `∑_{D dominating} x^{|D|}` over `ℚ`. -/
noncomputable def dominationPoly {n : ℕ} (G : SimpleGraph (Fin n)) : ℚ[X] :=
  ∑ D ∈ (Finset.univ : Finset (Finset (Fin n))).filter (IsDominating G), (X : ℚ[X]) ^ D.card

theorem main : ∀ n : ℕ, 2 ≤ n →
    dominationPoly (⊤ : SimpleGraph (Fin n)) = (X + 1) ^ n - 1 ∧
    Nonempty ((dominationPoly (⊤ : SimpleGraph (Fin n))).Gal ≃* (ZMod n)ˣ) := by
  sorry

end OMA.S_arxiv_2611_37797
