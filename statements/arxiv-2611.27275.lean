import Mathlib

/-!
# Equivariance of maximal classes of a line

Source: https://arxiv.org/abs/2611.27275, Lemma 4,
by Zhilin Zhang and Shenglin Zhou.

The class of a point is given by an equivariant map to the finite
index set of a partition. Under a group element, a line's class
intersection sizes are permuted and its maximal classes are carried
to the maximal classes of the image line. Thus the multiset, maximum,
and number of maximal classes are constant on any transitive family
of lines.
-/

namespace OMA.S_arxiv_2611_27275

def imageLine {G V : Type} [Group G] [MulAction G V] (g : G) (L : Finset V) :
    Finset V :=
  L.map (MulAction.toPerm g).toEmbedding

def classCount {V I : Type} [DecidableEq I] (cls : V → I) (L : Finset V) (i : I) : ℕ :=
  (L.filter (fun v => cls v = i)).card

def rowType {V I : Type} [Fintype I] [DecidableEq I] (cls : V → I) (L : Finset V) :
    Multiset ℕ :=
  (Finset.univ : Finset I).val.map (classCount cls L)

def maxCount {V I : Type} [Fintype I] [DecidableEq I] (cls : V → I) (L : Finset V) : ℕ :=
  Finset.univ.sup (classCount cls L)

def maximal {V I : Type} [Fintype I] [DecidableEq I] (cls : V → I) (L : Finset V) :
    Finset I :=
  Finset.univ.filter (fun i => classCount cls L i = maxCount cls L)

theorem main :
    ∀ (G V I : Type) [Group G] [MulAction G V] [MulAction G I]
      [Fintype V] [Fintype I] [DecidableEq I] (cls : V → I)
      (lines : Set (Finset V)),
      (∀ (g : G) (v : V), cls (g • v) = g • cls v) →
      (∀ L ∈ lines, ∀ L' ∈ lines, ∃ g : G, imageLine g L = L') →
      (∀ L ∈ lines, ∀ L' ∈ lines,
        rowType cls L = rowType cls L' ∧ maxCount cls L = maxCount cls L' ∧
          (maximal cls L).card = (maximal cls L').card) ∧
      (∀ (g : G) (L : Finset V),
        maximal cls (imageLine g L) = (maximal cls L).map (MulAction.toPerm g).toEmbedding) := by
  sorry

end OMA.S_arxiv_2611_27275