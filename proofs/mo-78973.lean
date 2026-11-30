import OMAStatements.S_mo_78973

theorem OMA.solution : type_of% @OMA.S_mo_78973.main := by
  refine ⟨SimpleGraph.pathGraph_connected 2, SimpleGraph.Subgraph.singletonSubgraph_connected, ?_⟩
  have hbot : (SimpleGraph.pathGraph 3).induce ({0, 2} : Set (Fin 3)) = ⊥ := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    simp only [SimpleGraph.induce_adj, SimpleGraph.bot_adj, iff_false]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      norm_num [SimpleGraph.pathGraph_adj]
  rw [hbot]
  intro h
  have hr := h ⟨0, by simp⟩ ⟨2, by simp⟩
  rw [SimpleGraph.reachable_bot] at hr
  have hf := congrArg Subtype.val hr
  exact (by decide : (0 : Fin 3) ≠ 2) hf