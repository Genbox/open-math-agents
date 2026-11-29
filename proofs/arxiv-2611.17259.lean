import OMAStatements.S_arxiv_2611_17259
import Mathlib

open Finset OMA.S_arxiv_2611_17259

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_17259.main := by
  intro V inst G hG
  classical
  have hdist (u v : V) : G.dist u v ≤ diameter G := by
    unfold diameter
    exact le_trans (Finset.le_sup (f := fun v => G.dist u v) (Finset.mem_univ v))
      (Finset.le_sup (f := fun u => Finset.univ.sup fun v => G.dist u v) (Finset.mem_univ u))
  have htri (u v w : V) : G.dist u v + G.dist u w + G.dist v w ≤ triameter G := by
    unfold triameter
    exact le_trans (Finset.le_sup (f := fun w => G.dist u v + G.dist u w + G.dist v w) (Finset.mem_univ w))
      (le_trans (Finset.le_sup (f := fun v => Finset.univ.sup fun w => G.dist u v + G.dist u w + G.dist v w) (Finset.mem_univ v))
        (Finset.le_sup (f := fun u => Finset.univ.sup fun v => Finset.univ.sup fun w => G.dist u v + G.dist u w + G.dist v w) (Finset.mem_univ u)))
  constructor
  · have h : diameter G ≤ triameter G / 2 := by
      unfold diameter
      apply Finset.sup_le
      intro u hu
      apply Finset.sup_le
      intro v hv
      have hh := htri u v u
      rw [SimpleGraph.dist_self, (show G.dist v u = G.dist u v from SimpleGraph.dist_comm)] at hh
      omega
    omega
  · unfold triameter
    apply Finset.sup_le
    intro u hu
    apply Finset.sup_le
    intro v hv
    apply Finset.sup_le
    intro w hw
    have h1 := hdist u v
    have h2 := hdist u w
    have h3 := hdist v w
    omega