import OMAStatements.S_mo_430056

theorem OMA.solution : type_of% @OMA.S_mo_430056.main := by
  intro X _ A J C L R x y hL hR hdis hunion hJA hCA hconn hx hy ⟨hxL, hyR⟩
  have hcover : C ⊆ L ∪ R := by
    rw [hunion]
    intro z hz hzJ
    exact hCA hz (hJA hzJ)
  have hleft : C ⊆ L :=
    hconn.subset_left_of_subset_union hL hR hdis hcover ⟨x, hx, hxL⟩
  exact (Set.disjoint_left.mp hdis) (hleft hy) hyR