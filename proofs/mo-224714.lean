import OMAStatements.S_mo_224714

open OMA.S_mo_224714

theorem OMA.solution : type_of% @OMA.S_mo_224714.main := by
  intro A B a
  let root : treePart (B := B) a := ⟨Sum.inl a, by simp [treePart]⟩
  have heq : (completeBipartiteGraph A B).induce (treePart a) = SimpleGraph.starGraph root := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    simp only [treePart, Set.mem_setOf_eq] at hx hy
    cases x <;> cases y <;> simp_all [completeBipartiteGraph, SimpleGraph.starGraph_adj, root, Subtype.ext_iff]
  constructor
  · rw [heq]
    exact SimpleGraph.isTree_starGraph root
  · intro x hx y hy
    cases x <;> cases y <;> simp_all [treePart, completeBipartiteGraph]