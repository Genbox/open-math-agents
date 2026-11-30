import OMAStatements.S_arxiv_2608_22815

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_22815.main := by
  intro V I _ _ L f p hp
  apply le_antisymm
  · refine sup_le le_sup_left ?_
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hr : f i - p i ∈ L ⊔ Submodule.span ℝ (Set.range fun i => f i - p i) :=
      Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)
    have hl : p i ∈ L ⊔ Submodule.span ℝ (Set.range fun i => f i - p i) :=
      Submodule.mem_sup_left (hp i)
    simpa using (L ⊔ Submodule.span ℝ (Set.range fun i => f i - p i)).add_mem hr hl
  · refine sup_le le_sup_left ?_
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hf : f i ∈ L ⊔ Submodule.span ℝ (Set.range f) :=
      Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)
    have hl : p i ∈ L ⊔ Submodule.span ℝ (Set.range f) := Submodule.mem_sup_left (hp i)
    exact (L ⊔ Submodule.span ℝ (Set.range f)).sub_mem hf hl