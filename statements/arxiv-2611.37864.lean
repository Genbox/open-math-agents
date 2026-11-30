import Mathlib

/-!
# Sequences of clique isolation numbers

Source: https://arxiv.org/abs/2611.37864, "Solution to a problem on sequences of clique isolation
numbers".

For a finite simple graph `G` and a positive integer `k`, the `k`-clique isolation number `ι(G,k)`
is the size of a smallest vertex set `D` whose closed neighbourhood `N[D]` meets the vertex set of
every `k`-clique of `G` (equivalently `G - N[D]` contains no `k`-clique). So `ι(G,1)` is the
domination number and `ι(G,2)` is the vertex-edge domination number.

The paper shows that an integer sequence `a₁, …, a_k` is realised as
`(ι(G,1), …, ι(G,k))` for some graph `G` if and only if `a₁ ≥ … ≥ a_k ≥ 0`.

`main` formalizes the necessity direction: for every finite graph and every `k ≥ 1`,
`ι(G,k+1) ≤ ι(G,k)` (nonnegativity is automatic in `ℕ`). The converse, constructing a graph
realising a given non-increasing sequence, is NOT covered here.
-/

namespace OMA.S_arxiv_2611_37864

/-- `D` isolates all `k`-cliques of `G`: the closed neighbourhood `N[D]` meets every `k`-clique. -/
def Isolates {V : Type} (G : SimpleGraph V) (k : ℕ) (D : Finset V) : Prop :=
  ∀ s : Finset V, G.IsNClique k s → ∃ v ∈ s, v ∈ D ∨ ∃ d ∈ D, G.Adj d v

/-- The `k`-clique isolation number `ι(G,k)`: the least size of a set isolating all `k`-cliques. -/
noncomputable def cliqueIsolation {V : Type} (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ D : Finset V, D.card = m ∧ Isolates G k D}

/-- Necessity direction of the characterization: the clique isolation numbers `ι(G,k)` of a finite
graph form a non-increasing sequence in `k ≥ 1`. -/
theorem main :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (k : ℕ), 1 ≤ k →
      cliqueIsolation G (k + 1) ≤ cliqueIsolation G k := by
  sorry

end OMA.S_arxiv_2611_37864
