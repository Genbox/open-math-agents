import OMAStatements.S_arxiv_2611_25766

open OMA.S_arxiv_2611_25766

private theorem quotient_spectrum {G : Type} [Group G] [Finite G]
    (L : Subgroup G) [L.Normal] : groupSpectrum (G ⧸ L) ⊆ groupSpectrum G := by
  rintro _ ⟨q, rfl⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  let f := QuotientGroup.mk' L
  change orderOf (f x) ∈ groupSpectrum G
  exact ⟨x ^ (orderOf x / orderOf (f x)),
    orderOf_pow_orderOf_div (orderOf_pos x).ne' (orderOf_map_dvd f x)⟩

private theorem subgroup_spectrum {G : Type} [Group G] (K : Subgroup G) :
    groupSpectrum K ⊆ groupSpectrum G := by
  rintro _ ⟨x, rfl⟩
  exact ⟨x, orderOf_injective K.subtype Subtype.val_injective x⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_25766.main := by
  intro G _ _
  refine ⟨fun K L _ => ⟨quotient_spectrum L, subgroup_spectrum K⟩, ?_⟩
  intro Ω hG hsub hquot
  refine ⟨hG, ?_⟩
  intro K L _ hproper heq
  by_cases hK : K = ⊤
  · subst K
    exact hquot L (hproper.resolve_left (not_not_intro rfl)) heq
  · apply hsub K hK
    apply Set.Subset.antisymm
    · rw [← hG]
      exact subgroup_spectrum K
    · rw [← heq]
      exact quotient_spectrum L