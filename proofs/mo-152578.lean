import OMAStatements.S_mo_152578

open OMA.S_mo_152578

theorem OMA.solution : type_of% @OMA.S_mo_152578.main := by
  intro V G n c e hχ i j
  constructor
  · rintro ⟨u, v, huv, hu, hv⟩ he
    apply c.valid huv
    apply e.injective
    simpa [hu, hv] using he
  · intro hij
    let k := e.symm j
    have hik : i ≠ k := by
      intro he
      apply hij
      simpa [k, he]
    have hedge : ∃ u v, G.Adj u v ∧ c u = i ∧ c v = k := by
      by_contra hn
      let recolor : Fin n → Fin n := fun a => if a = i then k else a
      have hvalid : ∀ {u v}, G.Adj u v → recolor (c u) ≠ recolor (c v) := by
        intro u v huv he
        have hneq := c.valid huv
        dsimp [recolor] at he
        split_ifs at he with hu hv
        · exact hneq (hu.trans hv.symm)
        · exact hn ⟨u,v,huv,hu,he.symm⟩
        · exact hn ⟨v,u,huv.symm,by assumption,he⟩
        · exact hneq he
      let c' : G.Coloring (Fin n) := SimpleGraph.Coloring.mk (fun v => recolor (c v)) hvalid
      have hsurj := (SimpleGraph.le_chromaticNumber_iff_forall_surjective.mp hχ) c'
      obtain ⟨v, hv⟩ := hsurj i
      change recolor (c v) = i at hv
      dsimp [recolor] at hv
      split_ifs at hv with hvi
      · exact hik hv.symm
      · exact hvi hv
    obtain ⟨u,v,huv,hu,hv⟩ := hedge
    exact ⟨u,v,huv,hu,by simpa [k] using congrArg e hv⟩